//! `#[derive(Junco)]`: record schemas for structs and string constants for fieldless enums.

use proc_macro::TokenStream;
use proc_macro2::TokenStream as TokenStream2;
use quote::quote;
use syn::{Data, DeriveInput, Fields, GenericParam, parse_macro_input, parse_quote};

/// Largest record a store accepts (`history_syntax::MAX_ARITY`).
const MAX_FIELDS: usize = 8;

/// Implements `junco_policy::Junco` for a struct with named fields, or `JuncoValue`, `as_str`,
/// `Display`, `FromStr` and `Into<Value>` for a fieldless enum.
#[proc_macro_derive(Junco)]
pub fn derive_junco(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    match &input.data {
        Data::Struct(data) => match &data.fields {
            Fields::Named(fields) => record(&input, fields),
            _ => unsupported(&input),
        },
        Data::Enum(data) => constants(&input, data),
        Data::Union(_) => unsupported(&input),
    }
    .into()
}

fn unsupported(input: &DeriveInput) -> TokenStream2 {
    syn::Error::new_spanned(
        input,
        "Junco needs a struct with named fields or a fieldless enum",
    )
    .to_compile_error()
}

fn record(input: &DeriveInput, fields: &syn::FieldsNamed) -> TokenStream2 {
    if fields.named.is_empty() || fields.named.len() > MAX_FIELDS {
        return syn::Error::new_spanned(input, "a record has 1 to 8 fields").to_compile_error();
    }
    let mut generics = input.generics.clone();
    for param in &mut generics.params {
        if let GenericParam::Type(param) = param {
            param.bounds.push(parse_quote!(::junco_policy::JuncoValue));
        }
    }
    let (impl_generics, ty_generics, where_clause) = generics.split_for_impl();
    let name = &input.ident;
    let idents: Vec<_> = fields
        .named
        .iter()
        .map(|f| f.ident.as_ref().unwrap())
        .collect();
    let names: Vec<_> = idents
        .iter()
        .map(|ident| {
            let ident = ident.to_string();
            ident.strip_prefix("r#").unwrap_or(&ident).to_owned()
        })
        .collect();
    let types: Vec<_> = fields.named.iter().map(|f| &f.ty).collect();
    quote! {
        impl #impl_generics ::junco_policy::Junco for #name #ty_generics #where_clause {
            const FIELDS: &'static [(&'static str, ::junco_policy::Ty)] =
                &[#((#names, <#types as ::junco_policy::JuncoValue>::TY)),*];
            const CONSTANTS: &'static [::core::option::Option<&'static [&'static str]>] =
                &[#(<#types as ::junco_policy::JuncoValue>::CONSTANTS),*];
            fn into_record(self) -> ::junco_policy::Record {
                ::junco_policy::Record::new([
                    #((#names, ::junco_policy::JuncoValue::into_value(self.#idents))),*
                ])
            }
        }
    }
}

/// `NoContact` -> `no_contact`.
fn snake_case(ident: &str) -> String {
    let mut out = String::with_capacity(ident.len() + 4);
    for (i, c) in ident.chars().enumerate() {
        if c.is_uppercase() && i > 0 {
            out.push('_');
        }
        out.extend(c.to_lowercase());
    }
    out
}

fn constants(input: &DeriveInput, data: &syn::DataEnum) -> TokenStream2 {
    if data.variants.is_empty() {
        return syn::Error::new_spanned(input, "Junco enums are fieldless").to_compile_error();
    }
    if let Some(variant) = data
        .variants
        .iter()
        .find(|v| !matches!(v.fields, Fields::Unit))
    {
        return syn::Error::new_spanned(variant, "Junco enums are fieldless").to_compile_error();
    }
    let name = &input.ident;
    let (impl_generics, ty_generics, where_clause) = input.generics.split_for_impl();
    let variants: Vec<_> = data.variants.iter().map(|v| &v.ident).collect();
    let strings: Vec<_> = variants
        .iter()
        .map(|v| snake_case(&v.to_string()))
        .collect();
    quote! {
        impl #impl_generics #name #ty_generics #where_clause {
            #[doc = "Name of this constant in records and policies."]
            pub const fn as_str(&self) -> &'static str {
                match self { #(Self::#variants => #strings),* }
            }
        }
        impl #impl_generics ::core::fmt::Display for #name #ty_generics #where_clause {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                f.write_str(self.as_str())
            }
        }
        impl #impl_generics ::core::str::FromStr for #name #ty_generics #where_clause {
            type Err = ::std::string::String;
            fn from_str(text: &str) -> ::core::result::Result<Self, Self::Err> {
                match text {
                    #(#strings => ::core::result::Result::Ok(Self::#variants),)*
                    other => ::core::result::Result::Err(::std::format!(
                        "invalid {}: {other:?}",
                        ::core::stringify!(#name)
                    )),
                }
            }
        }
        impl #impl_generics ::core::convert::From<#name #ty_generics> for ::junco_policy::Value #where_clause {
            fn from(value: #name #ty_generics) -> Self {
                ::junco_policy::Value::str(value.as_str())
            }
        }
        impl #impl_generics ::junco_policy::JuncoValue for #name #ty_generics #where_clause {
            const TY: ::junco_policy::Ty = ::junco_policy::Ty::Str;
            const CONSTANTS: ::core::option::Option<&'static [&'static str]> =
                ::core::option::Option::Some(&[#(#strings),*]);
            fn into_value(self) -> ::junco_policy::Value {
                ::junco_policy::Value::str(self.as_str())
            }
        }
    }
}
