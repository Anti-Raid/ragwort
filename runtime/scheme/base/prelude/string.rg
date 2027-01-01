; scheme/string: strings, characters and string cursors. Most procedures wrap an intrinsic of the VM. A helper procedure is bound with
; letrec around the procedure that uses it, so it is created once and the library does not export it.

(provide (all-var-defined-out))

(define string? (lambda (x) (rg/intr string? x)))
(define string-length (lambda (s) (rg/intr string-length s)))
(define string-append
  (case-lambda
    ((s t) (rg/intr string-append s t))
    (xs (rg/intr/apply string-append xs))))
; `to-string` returns `x` as `display` writes it. The library has no printer of its own, so it writes with the arena's printer.
(define to-string (lambda (x) #~"{x}"))
(define substring
  (case-lambda
    ((s start) (rg/intr substring s start))
    ((s start end) (rg/intr substring s start end))))
(define string-ref (lambda (s k) (rg/intr string-ref s k)))
(define string=?
  (case-lambda
    ((s t) (rg/intr string=? s t))
    ((s . ss) (rg/intr/apply string=? s ss))))
(define string<?
  (case-lambda
    ((s t) (rg/intr string<? s t))
    ((s . ss) (rg/intr/apply string<? s ss))))
(define string>?
  (case-lambda
    ((s t) (rg/intr string>? s t))
    ((s . ss) (rg/intr/apply string>? s ss))))
(define string<=?
  (case-lambda
    ((s t) (rg/intr string<=? s t))
    ((s . ss) (rg/intr/apply string<=? s ss))))
(define string>=?
  (case-lambda
    ((s t) (rg/intr string>=? s t))
    ((s . ss) (rg/intr/apply string>=? s ss))))
(define string->list
  (case-lambda
    ((s) (rg/intr string->list s))
    ((s start) (rg/intr string->list s start))
    ((s start end) (rg/intr string->list s start end))))
(define string-join
  (case-lambda
    ((strs) (rg/intr string-join strs))
    ((strs sep) (rg/intr string-join strs sep))))
(define char? (lambda (x) (rg/intr char? x)))
(define char->integer (lambda (c) (rg/intr char->integer c)))
(define integer->char (lambda (n) (rg/intr integer->char n)))
; The comparisons of two characters run here. Any other call, and a call with a non-character, takes the intrinsic, which keeps
; its results and errors.
(define char=?
  (case-lambda
    ((a b)
     (cond ((and (rg/intr char? a) (rg/intr char? b)) (rg/intr eq? a b))
           (else (rg/intr char=? a b))))
    ((a . cs) (rg/intr/apply char=? a cs))))
(define char<?
  (case-lambda
    ((a b)
     (cond ((and (rg/intr char? a) (rg/intr char? b)) (rg/intr < (rg/intr char->integer a) (rg/intr char->integer b)))
           (else (rg/intr char<? a b))))
    ((a . cs) (rg/intr/apply char<? a cs))))
(define char>?
  (case-lambda
    ((a b)
     (cond ((and (rg/intr char? a) (rg/intr char? b)) (rg/intr > (rg/intr char->integer a) (rg/intr char->integer b)))
           (else (rg/intr char>? a b))))
    ((a . cs) (rg/intr/apply char>? a cs))))
(define char<=?
  (case-lambda
    ((a b)
     (cond ((and (rg/intr char? a) (rg/intr char? b)) (rg/intr <= (rg/intr char->integer a) (rg/intr char->integer b)))
           (else (rg/intr char<=? a b))))
    ((a . cs) (rg/intr/apply char<=? a cs))))
(define char>=?
  (case-lambda
    ((a b)
     (cond ((and (rg/intr char? a) (rg/intr char? b)) (rg/intr >= (rg/intr char->integer a) (rg/intr char->integer b)))
           (else (rg/intr char>=? a b))))
    ((a . cs) (rg/intr/apply char>=? a cs))))

; More procedures on characters and strings, beyond the basic ones above.
(define char-alphabetic? (lambda (c) (rg/intr char-alphabetic? c)))
(define char-numeric? (lambda (c) (rg/intr char-numeric? c)))
(define char-whitespace? (lambda (c) (rg/intr char-whitespace? c)))
(define char-upper-case? (lambda (c) (rg/intr char-upper-case? c)))
(define char-lower-case? (lambda (c) (rg/intr char-lower-case? c)))
(define digit-value (lambda (c) (rg/intr digit-value c)))
(define char-upcase (lambda (c) (rg/intr char-upcase c)))
(define char-downcase (lambda (c) (rg/intr char-downcase c)))
(define char-foldcase (lambda (c) (rg/intr char-foldcase c)))
(define char-ci=? (lambda (c . cs) (rg/intr/apply char-ci=? c cs)))
(define char-ci<? (lambda (c . cs) (rg/intr/apply char-ci<? c cs)))
(define char-ci>? (lambda (c . cs) (rg/intr/apply char-ci>? c cs)))
(define char-ci<=? (lambda (c . cs) (rg/intr/apply char-ci<=? c cs)))
(define char-ci>=? (lambda (c . cs) (rg/intr/apply char-ci>=? c cs)))
(define make-string
  (case-lambda
    ((k) (rg/intr make-string k))
    ((k c) (rg/intr make-string k c))))
(define string (lambda cs (rg/intr list->string cs)))
(define list->string (lambda (cs) (rg/intr list->string cs)))
(define string-upcase (lambda (s) (rg/intr string-upcase s)))
(define string-downcase (lambda (s) (rg/intr string-downcase s)))
(define string-foldcase (lambda (s) (rg/intr string-foldcase s)))
(define string-ci=? (lambda (s . ss) (rg/intr/apply string-ci=? s ss)))
(define string-ci<? (lambda (s . ss) (rg/intr/apply string-ci<? s ss)))
(define string-ci>? (lambda (s . ss) (rg/intr/apply string-ci>? s ss)))
(define string-ci<=? (lambda (s . ss) (rg/intr/apply string-ci<=? s ss)))
(define string-ci>=? (lambda (s . ss) (rg/intr/apply string-ci>=? s ss)))
(define string->vector
  (case-lambda
    ((s) (rg/intr string->vector s))
    ((s start) (rg/intr string->vector s start))
    ((s start end) (rg/intr string->vector s start end))))
(define vector->string
  (case-lambda
    ((v) (rg/intr vector->string v))
    ((v start) (rg/intr vector->string v start))
    ((v start end) (rg/intr vector->string v start end))))

; Returns the string of the characters that `f` returns for the characters of the strings. `f` is called as `map` calls it for lists.
; The loop is inside the lambda, as in `map`, so a call with one string is unfolded into the caller. It walks the string with
; cursors and appends the characters to a string builder. The loop carries the builder and the length of the string so far, so a
; continuation that enters the loop again builds its own string. With several strings it calls `%string-map/many`.
(define string-map
  (lambda (f s . more)
    (if (rg/intr null? more)
         (let ((end (rg/intr string-cursor-end s)))
           (letrec ((each (lambda (at out length)
                             (if (rg/intr string-cursor=? at end)
                                  (rg/intr string-builder->string out length)
                                  (let ((c (rg/intr string-ref s at)))
                                    (let ((mapped (f c)))
                                      (each
                                            (rg/intr string-cursor-after at c)
                                            (rg/intr string-builder-add! out length mapped)
                                            (rg/intr string-builder-length-after length mapped))))))))
             (each (rg/intr string-cursor-start s) (rg/intr make-string-builder (rg/intr string-byte-length s)) 0)))
         (rg/intr apply %string-map/many f s more))))
; Maps `f` over the characters of several strings, until the shortest ends.
; The helpers below walk lists of characters as `map` and `for-each` do for lists. They are here so that this library needs no other.
(define %string-map/many
  (letrec ((map1 (lambda (f xs)
                    (if (rg/intr null? xs) '() (rg/intr cons (f (rg/intr car xs)) (map1 f (rg/intr cdr xs))))))
            (any-null? (lambda (ls)
                         (cond ((rg/intr null? ls) #f)
                               ((rg/intr null? (rg/intr car ls)) #t)
                               (else (any-null? (rg/intr cdr ls))))))
            (cars (lambda (ls) (map1 (lambda (l) (rg/intr car l)) ls)))
            (cdrs (lambda (ls) (map1 (lambda (l) (rg/intr cdr l)) ls)))
            (mapn (lambda (f ls)
                    (if (any-null? ls) '() (rg/intr cons (rg/intr apply f (cars ls)) (mapn f (cdrs ls)))))))
    (lambda (f s . more)
      (rg/intr list->string (mapn f (rg/intr cons (rg/intr string->list s) (map1 (lambda (text) (rg/intr string->list text)) more)))))))
; The loop of `string-for-each` is inside the lambda, as in `for-each`, so a call with one string is unfolded into the caller. It
; walks the string with cursors, so it makes no list of the characters. With several strings it calls `%string-for-each/many`.
(define string-for-each
  (lambda (f s . more)
    (if (rg/intr null? more)
         (let ((end (rg/intr string-cursor-end s)))
           (letrec ((each (lambda (at)
                             (if (rg/intr string-cursor=? at end)
                                  (rg/intr void)
                                  (let ((c (rg/intr string-ref s at)))
                                    (let ((_ (f c))) (each (rg/intr string-cursor-after at c))))))))
             (each (rg/intr string-cursor-start s))))
         (rg/intr apply %string-for-each/many f s more))))
; Calls `f` on the characters at each position of the strings, until the shortest string ends.
(define %string-for-each/many
  (letrec ((map1 (lambda (f xs)
                    (if (rg/intr null? xs) '() (rg/intr cons (f (rg/intr car xs)) (map1 f (rg/intr cdr xs))))))
            (any-null? (lambda (ls)
                         (cond ((rg/intr null? ls) #f)
                               ((rg/intr null? (rg/intr car ls)) #t)
                               (else (any-null? (rg/intr cdr ls))))))
            (cars (lambda (ls) (map1 (lambda (l) (rg/intr car l)) ls)))
            (cdrs (lambda (ls) (map1 (lambda (l) (rg/intr cdr l)) ls)))
            (eachn (lambda (f ls)
                     (if (any-null? ls)
                          (rg/intr void)
                          (let ((_ (rg/intr apply f (cars ls)))) (eachn f (cdrs ls)))))))
    (lambda (f s . more)
      (eachn f (rg/intr cons (rg/intr string->list s) (map1 (lambda (text) (rg/intr string->list text)) more))))))
(define string-prefix? (lambda (s prefix) (rg/intr string-prefix? s prefix)))
(define string-suffix? (lambda (s suffix) (rg/intr string-suffix? s suffix)))
(define string-contains? (lambda (s part) (rg/intr string-contains? s part)))

; `string-split` and `string-trim` work as in Racket, with Racket's keyword options as positional arguments after `sep`, in the order
; below. `sep` is a string, or #f to mean whitespace.
; `(string-split s [sep #f] [trim? #t] [repeat? #f])`
(define string-split
  (case-lambda
    ((s) (rg/intr string-split s #f #t #f))
    ((s sep) (rg/intr string-split s sep #t #f))
    ((s sep trim?) (rg/intr string-split s sep trim? #f))
    ((s sep trim? repeat?) (rg/intr string-split s sep trim? repeat?))))
; `(string-trim s [sep #f] [left? #t] [right? #t] [repeat? #f])`
(define string-trim
  (case-lambda
    ((s) (rg/intr string-trim s #f #t #t #f))
    ((s sep) (rg/intr string-trim s sep #t #t #f))
    ((s sep left?) (rg/intr string-trim s sep left? #t #f))
    ((s sep left? right?) (rg/intr string-trim s sep left? right? #f))
    ((s sep left? right? repeat?) (rg/intr string-trim s sep left? right? repeat?))))
; `(string-replace s from to [all? #t])`
(define string-replace
  (case-lambda
    ((s from to) (rg/intr string-replace s from to #t))
    ((s from to all?) (rg/intr string-replace s from to all?))))
(define string-find
  (case-lambda
    ((s part) (rg/intr string-find s part))
    ((s part start) (rg/intr string-find s part start))))
(define string-find-last
  (case-lambda
    ((s part) (rg/intr string-find-last s part))
    ((s part end) (rg/intr string-find-last s part end))))

; String cursors: positions that take constant time to use in any text. A procedure that takes a position takes an index or a cursor.
(define string-find-cursor
  (case-lambda
    ((s part) (rg/intr string-find-cursor s part))
    ((s part start) (rg/intr string-find-cursor s part start))))
(define string-find-last-cursor
  (case-lambda
    ((s part) (rg/intr string-find-last-cursor s part))
    ((s part end) (rg/intr string-find-last-cursor s part end))))
(define string-cursor? (lambda (v) (rg/intr string-cursor? v)))
(define string-cursor-start (lambda (s) (rg/intr string-cursor-start s)))
(define string-cursor-end (lambda (s) (rg/intr string-cursor-end s)))
(define string-cursor-next (lambda (s cursor) (rg/intr string-cursor-next s cursor)))
(define string-cursor-after (lambda (cursor c) (rg/intr string-cursor-after cursor c)))
(define string-cursor-prev (lambda (s cursor) (rg/intr string-cursor-prev s cursor)))
(define string-cursor->index (lambda (s cursor) (rg/intr string-cursor->index s cursor)))
(define string-index->cursor (lambda (s k) (rg/intr string-index->cursor s k)))
(define string-cursor=? (lambda (a b) (rg/intr string-cursor=? a b)))
(define string-cursor<? (lambda (a b) (rg/intr string-cursor<? a b)))
(define string-cursor-offset (lambda (cursor) (rg/intr string-cursor-offset cursor)))
(define string-offset->cursor (lambda (s offset) (rg/intr string-offset->cursor s offset)))
(define string-byte-length (lambda (s) (rg/intr string-byte-length s)))
(define string-byte-ref (lambda (s offset) (rg/intr string-byte-ref s offset)))

; A string buffer is the simple way to build a string: `string-buffer-add!` appends a character or a string in place.
(define make-string-buffer
  (lambda room (rg/intr make-string-buffer (if (rg/intr null? room) 0 (rg/intr car room)))))
(define string-buffer? (lambda (x) (rg/intr string-buffer? x)))
(define string-buffer-add! (lambda (b x) (rg/intr string-buffer-add! b x)))
(define string-buffer-length (lambda (b) (rg/intr string-buffer-length b)))
(define string-buffer->string (lambda (b) (rg/intr string-buffer->string b)))

; A string builder is the lower level under a buffer, for a loop that a continuation can enter again. It is used with a length: the number of its bytes that belong to the string so far. `string-builder-add!` returns
; the builder to go on with, which is a new one if the builder had no room or `length` was not all it held. So keep both:
;
;   (let loop ([b (make-string-builder)] [n 0] [xs '(#\a "bc")])
;     (if (null? xs)
;         (string-builder->string b n)
;         (loop (string-builder-add! b n (car xs)) (string-builder-length-after n (car xs)) (cdr xs))))
(define make-string-builder
  (lambda room (rg/intr make-string-builder (if (rg/intr null? room) 0 (rg/intr car room)))))
(define string-builder? (lambda (x) (rg/intr string-builder? x)))
(define string-builder-add! (lambda (b length x) (rg/intr string-builder-add! b length x)))
(define string-builder-length-after (lambda (length x) (rg/intr string-builder-length-after length x)))
(define string-builder->string (lambda (b length) (rg/intr string-builder->string b length)))
