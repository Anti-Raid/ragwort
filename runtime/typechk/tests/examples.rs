//! Checks the code of `docs/typed-ragwort/EXAMPLES.md`, so that it stays true.

mod common;

use std::path::PathBuf;

#[test]
fn the_examples_of_the_documentation_have_no_type_errors() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../docs/typed-ragwort/EXAMPLES.md");
    let text = std::fs::read_to_string(path).expect("the examples are in the repository");
    let mut program = String::from("(host-declare host/get-scale 0)\n");
    let mut in_code = false;
    for line in text.lines() {
        match line {
            "```scheme" => in_code = true,
            "```" => in_code = false,
            _ if in_code => {
                program.push_str(line);
                program.push('\n');
            }
            _ => {}
        }
    }
    assert!(program.contains("(define: (sum-scaled "), "the code blocks were not found");
    common::accepts(&[&program]);
}
