; scheme/debug: what the running code is, level by level (similar to Luau's `debug.info` and `debug.traceback`).

(provide (all-var-defined-out))

(define debug/info (lambda args (rg/req/apply debug-info args)))
(define debug/traceback (lambda args (rg/req/apply debug-traceback args)))
