fn main() {
    println!("cargo:rerun-if-changed=integration/agentgateway/ext_mcp.proto");
    // The `junco-extmcp` server's gRPC types; `protox` needs no `protoc`.
    #[cfg(feature = "agentgateway")]
    {
        let fds = protox::compile(
            ["integration/agentgateway/ext_mcp.proto"],
            ["integration/agentgateway"],
        )
        .expect("compile ext_mcp.proto");
        tonic_prost_build::configure()
            .build_client(false)
            .compile_fds(fds)
            .expect("generate ext_mcp");
    }
}
