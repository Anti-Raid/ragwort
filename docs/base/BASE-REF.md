# Ragwort Base Reference

Ragwort is a scheme-like language (with some functionality taken from racket) w/ support for first class continuations, first class (and VM-optimized coroutines) that is designed specifically to be sandboxed against untrusted user input as well as embedder-extendable. A future JIT is planned (but is not currently implemented) and will most likely involve use of wasmtime

## Coroutines

```
()
```