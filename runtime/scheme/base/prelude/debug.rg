; scheme/debug: what the running code is, level by level (similar to Luau's `debug.info` and `debug.traceback`).

(provide (all-var-defined-out))

; One clause for each count of arguments that the request takes, so the runtime gets a fixed number of them. A coroutine can come
; first, as the request describes.
(define debug/info
  (case-lambda
    ((target options) (rg/intr debug-info target options))
    ((co level options) (rg/intr debug-info co level options))))
(define debug/traceback
  (case-lambda
    (() (rg/intr debug-traceback))
    ((first) (rg/intr debug-traceback first))
    ((first second) (rg/intr debug-traceback first second))
    ((co message level) (rg/intr debug-traceback co message level))))
