; scheme/debug: what the running code is, level by level (similar to Luau's `debug.info` and `debug.traceback`).

(provide (all-var-defined-out))

; One clause for each count of arguments that the request takes, so the runtime gets a fixed number of them. A coroutine can come
; first, as the request describes.
(define debug/info
  (case-lambda
    ((target options) (rg/req debug-info target options))
    ((co level options) (rg/req debug-info co level options))))
(define debug/traceback
  (case-lambda
    (() (rg/req debug-traceback))
    ((first) (rg/req debug-traceback first))
    ((first second) (rg/req debug-traceback first second))
    ((co message level) (rg/req debug-traceback co message level))))
