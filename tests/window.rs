use history_analysis::{Domains, Inclusion, PolicyAnalyzer};
use junco_core::CompileError;
use junco_policy::{JuncoParser, LockEvent};

#[test]
fn analyzer_refuses_raw_window_and_orders_timed_windows() {
    let narrow = JuncoParser::from_str::<LockEvent<String, String>>(
        "forbid (_, edit, _) last 1 hour => any, [action == read], any",
    )
    .unwrap()
    .remove(0);
    let wide = JuncoParser::from_str::<LockEvent<String, String>>(
        "forbid (_, edit, _) last 2 hours => any, [action == read], any",
    )
    .unwrap()
    .remove(0);

    let mut analyzer = PolicyAnalyzer::new(Domains::infinite());
    assert_eq!(analyzer.add_rule(&narrow), Err(CompileError::Windowed));

    let n = analyzer.add_rule(&narrow.timed()).unwrap();
    let w = analyzer.add_rule(&wide.timed()).unwrap();

    assert!(matches!(
        analyzer.at_least_as_strict(&[w], &[n]),
        Ok(Inclusion::Holds)
    ));
    assert!(matches!(
        analyzer.at_least_as_strict(&[n], &[w]),
        Ok(Inclusion::Counterexample(_))
    ));
}
