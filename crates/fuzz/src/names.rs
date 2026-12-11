//! The names that generated programs call, read from the source of Scheme's libraries. So the fuzzer follows the libraries as
//! they change, without a list of its own.

use std::collections::BTreeMap;

use ragwort::{PrebuiltModule, SCHEME};

use crate::tokens::{datum_end, is_atom, tokens};

/// The procedures and raw primitives of Scheme's libraries.
pub struct Names {
    /// The names that the libraries define at their top level.
    pub procedures: Vec<String>,
    /// The raw primitives that the libraries call with `(rg/intr name argument ...)`, each with a number of arguments that
    /// some call passes. A raw primitive with another number of arguments does not compile.
    pub primitives: Vec<(String, usize)>,
}

impl Names {
    /// Reads the names from the source of the module `scheme` and of every module that it requires.
    pub fn scheme() -> Self {
        let mut texts = Vec::new();
        let mut seen = Vec::new();
        Self::gather(&SCHEME, &mut seen, &mut texts);
        let mut procedures = Vec::new();
        let mut primitives = BTreeMap::new();
        for text in texts {
            let tokens = tokens(text);
            for (at, token) in tokens.iter().enumerate() {
                let Some(name) = tokens.get(at + 2) else { continue };
                if token != "(" || !is_atom(name) {
                    continue;
                }
                if tokens[at + 1] == "define" && !name.starts_with('%') {
                    procedures.push(name.clone());
                } else if tokens[at + 1] == "rg/intr" {
                    primitives.entry(name.clone()).or_insert_with(|| Self::arguments(&tokens, at + 3));
                }
            }
        }
        procedures.sort();
        procedures.dedup();
        Self { procedures, primitives: primitives.into_iter().collect() }
    }

    /// Adds the source text of `module` and of the modules it requires to `texts`.
    fn gather(module: &'static PrebuiltModule, seen: &mut Vec<&'static str>, texts: &mut Vec<&'static str>) {
        if seen.contains(&module.name) {
            return;
        }
        seen.push(module.name);
        for file in module.files {
            texts.push(file.text);
        }
        for inner in module.requires.iter().chain(module.implicit) {
            Self::gather(inner, seen, texts);
        }
    }

    /// Counts the data from `start` to the bracket that closes the form around them.
    fn arguments(tokens: &[String], start: usize) -> usize {
        let mut count = 0;
        let mut at = start;
        while at < tokens.len() && !crate::tokens::is_close(&tokens[at]) {
            // A quote mark and the datum after it are one datum.
            count += 1;
            at = datum_end(tokens, at);
        }
        count
    }
}
