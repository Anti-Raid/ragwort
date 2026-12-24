# Intrinsics

Part of the [`ragwort_wasm_gc` Wasm ABI](README.md).

Every intrinsic has the export `gc_i_<name>(count: u32) -> u64`. It takes its `count` arguments from the top of the stack and returns
a value, or `ERROR_SENTINEL` if it fails. Section 4.8, in [Coroutines, records and calls](coroutines-records-and-calls.md), says how to
call one. The layout JSON has the same numbers of arguments: `intrinsic.<name>.args_min`, `args_max` and `args_even`.

| Function | Arguments |
| --- | --- |
| `gc_i_length` | 1 |
| `gc_i_list-tail` | 2 |
| `gc_i_list-ref` | 2 |
| `gc_i_reverse` | 1 |
| `gc_i_append` | 0 or more |
| `gc_i_assq` | 2 |
| `gc_i_assv` | 2 |
| `gc_i_assoc` | 2 |
| `gc_i_cons` | 2 |
| `gc_i_car` | 1 |
| `gc_i_cdr` | 1 |
| `gc_i_null?` | 1 |
| `gc_i_pair?` | 1 |
| `gc_i_list?` | 1 |
| `gc_i_memq` | 2 |
| `gc_i_memv` | 2 |
| `gc_i_member` | 2 |
| `gc_i_/` | 1 or more |
| `gc_i_expt` | 2 |
| `gc_i_quotient` | 2 |
| `gc_i_remainder` | 2 |
| `gc_i_modulo` | 2 |
| `gc_i_floor-quotient` | 2 |
| `gc_i_bitwise-and` | 0 or more |
| `gc_i_bitwise-ior` | 0 or more |
| `gc_i_bitwise-xor` | 0 or more |
| `gc_i_bitwise-not` | 1 |
| `gc_i_arithmetic-shift` | 2 |
| `gc_i_integer-length` | 1 |
| `gc_i_bit-count` | 1 |
| `gc_i_bit-set?` | 2 |
| `gc_i_bit-field` | 3 |
| `gc_i_bit-field-replace` | 4 |
| `gc_i_exact?` | 1 |
| `gc_i_inexact?` | 1 |
| `gc_i_nan?` | 1 |
| `gc_i_infinite?` | 1 |
| `gc_i_finite?` | 1 |
| `gc_i_zero?` | 1 |
| `gc_i_positive?` | 1 |
| `gc_i_negative?` | 1 |
| `gc_i_odd?` | 1 |
| `gc_i_even?` | 1 |
| `gc_i_max` | 1 or more |
| `gc_i_min` | 1 or more |
| `gc_i_abs` | 1 |
| `gc_i_gcd` | 0 or more |
| `gc_i_lcm` | 0 or more |
| `gc_i_numerator` | 1 |
| `gc_i_denominator` | 1 |
| `gc_i_floor` | 1 |
| `gc_i_ceiling` | 1 |
| `gc_i_truncate` | 1 |
| `gc_i_round` | 1 |
| `gc_i_integer-sqrt` | 1 |
| `gc_i_exact` | 1 |
| `gc_i_inexact` | 1 |
| `gc_i_string->number` | 1 to 2 |
| `gc_i_exp` | 1 |
| `gc_i_log` | 1 to 2 |
| `gc_i_sin` | 1 |
| `gc_i_cos` | 1 |
| `gc_i_tan` | 1 |
| `gc_i_asin` | 1 |
| `gc_i_acos` | 1 |
| `gc_i_atan` | 1 to 2 |
| `gc_i_sqrt` | 1 |
| `gc_i_make-rectangular` | 2 |
| `gc_i_make-polar` | 2 |
| `gc_i_real-part` | 1 |
| `gc_i_imag-part` | 1 |
| `gc_i_magnitude` | 1 |
| `gc_i_angle` | 1 |
| `gc_i_number->string` | 1 to 2 |
| `gc_i_+` | 0 or more |
| `gc_i_-` | 1 or more |
| `gc_i_*` | 0 or more |
| `gc_i_=` | 1 or more |
| `gc_i_<` | 1 or more |
| `gc_i_>` | 1 or more |
| `gc_i_<=` | 1 or more |
| `gc_i_>=` | 1 or more |
| `gc_i_number?` | 1 |
| `gc_i_real?` | 1 |
| `gc_i_rational?` | 1 |
| `gc_i_integer?` | 1 |
| `gc_i_exact-integer?` | 1 |
| `gc_i_fixnum?` | 1 |
| `gc_i_string-length` | 1 |
| `gc_i_string-append` | 0 or more |
| `gc_i_substring` | 2 to 3 |
| `gc_i_string-ref` | 2 |
| `gc_i_string=?` | 1 or more |
| `gc_i_string<?` | 1 or more |
| `gc_i_string>?` | 1 or more |
| `gc_i_string<=?` | 1 or more |
| `gc_i_string>=?` | 1 or more |
| `gc_i_string->list` | 1 to 3 |
| `gc_i_string-join` | 1 to 2 |
| `gc_i_char->integer` | 1 |
| `gc_i_integer->char` | 1 |
| `gc_i_char-alphabetic?` | 1 |
| `gc_i_char-numeric?` | 1 |
| `gc_i_char-whitespace?` | 1 |
| `gc_i_char-upper-case?` | 1 |
| `gc_i_char-lower-case?` | 1 |
| `gc_i_digit-value` | 1 |
| `gc_i_char-upcase` | 1 |
| `gc_i_char-downcase` | 1 |
| `gc_i_char-foldcase` | 1 |
| `gc_i_char-ci=?` | 1 or more |
| `gc_i_char-ci<?` | 1 or more |
| `gc_i_char-ci>?` | 1 or more |
| `gc_i_char-ci<=?` | 1 or more |
| `gc_i_char-ci>=?` | 1 or more |
| `gc_i_make-string` | 1 to 2 |
| `gc_i_list->string` | 1 |
| `gc_i_string-upcase` | 1 |
| `gc_i_string-downcase` | 1 |
| `gc_i_string-foldcase` | 1 |
| `gc_i_string-ci=?` | 1 or more |
| `gc_i_string-ci<?` | 1 or more |
| `gc_i_string-ci>?` | 1 or more |
| `gc_i_string-ci<=?` | 1 or more |
| `gc_i_string-ci>=?` | 1 or more |
| `gc_i_string->vector` | 1 to 3 |
| `gc_i_vector->string` | 1 to 3 |
| `gc_i_string->utf8` | 1 to 3 |
| `gc_i_utf8->string` | 1 to 3 |
| `gc_i_string-prefix?` | 2 |
| `gc_i_string-suffix?` | 2 |
| `gc_i_string-contains?` | 2 |
| `gc_i_string-find` | 2 to 3 |
| `gc_i_string-find-last` | 2 to 3 |
| `gc_i_string-find-cursor` | 2 to 3 |
| `gc_i_string-find-last-cursor` | 2 to 3 |
| `gc_i_string-cursor-start` | 1 |
| `gc_i_string-cursor-end` | 1 |
| `gc_i_string-cursor-next` | 2 |
| `gc_i_string-cursor-prev` | 2 |
| `gc_i_string-cursor->index` | 2 |
| `gc_i_string-index->cursor` | 2 |
| `gc_i_string-cursor<?` | 2 |
| `gc_i_string-cursor-offset` | 1 |
| `gc_i_string-offset->cursor` | 2 |
| `gc_i_string-byte-length` | 1 |
| `gc_i_string-byte-ref` | 2 |
| `gc_i_string-split` | 4 |
| `gc_i_string-trim` | 5 |
| `gc_i_string-replace` | 4 |
| `gc_i_symbol->string` | 1 |
| `gc_i_string->symbol` | 1 |
| `gc_i_gensym` | 0 to 1 |
| `gc_i_string->uninterned-symbol` | 1 |
| `gc_i_symbol-interned?` | 1 |
| `gc_i_keyword->string` | 1 |
| `gc_i_string->keyword` | 1 |
| `gc_i_external-kind` | 1 |
| `gc_i_keyword?` | 1 |
| `gc_i_symbol?` | 1 |
| `gc_i_string?` | 1 |
| `gc_i_string-interpolate` | 0 or more |
| `gc_i_char?` | 1 |
| `gc_i_string-cursor?` | 1 |
| `gc_i_string-cursor=?` | 2 |
| `gc_i_string-cursor-after` | 2 |
| `gc_i_char=?` | 1 or more |
| `gc_i_char<?` | 1 or more |
| `gc_i_char>?` | 1 or more |
| `gc_i_char<=?` | 1 or more |
| `gc_i_char>=?` | 1 or more |
| `gc_i_string-builder-add!` | 3 |
| `gc_i_string-builder->string` | 2 |
| `gc_i_string-buffer-add!` | 2 |
| `gc_i_string-buffer-length` | 1 |
| `gc_i_string-buffer->string` | 1 |
| `gc_i_make-string-builder` | 1 |
| `gc_i_string-builder?` | 1 |
| `gc_i_string-builder-length-after` | 2 |
| `gc_i_make-string-buffer` | 1 |
| `gc_i_string-buffer?` | 1 |
| `gc_i_make-bytevector` | 1 to 2 |
| `gc_i_bytevector-length` | 1 |
| `gc_i_bytevector-copy` | 1 to 3 |
| `gc_i_bytevector-mutable?` | 1 |
| `gc_i_bytevector-int-ref` | 4 |
| `gc_i_bytevector-int-set!` | 5 |
| `gc_i_make-vector` | 1 to 2 |
| `gc_i_vector` | 0 or more |
| `gc_i_vector-length` | 1 |
| `gc_i_vector-set!` | 3 |
| `gc_i_vector->list` | 1 |
| `gc_i_list->vector` | 1 |
| `gc_i_bytevector?` | 1 |
| `gc_i_vector?` | 1 |
| `gc_i_vector-ref` | 2 |
| `gc_i_make-table` | 0 to 1 |
| `gc_i_table-delete!` | 2 |
| `gc_i_table-clear!` | 1 |
| `gc_i_table->vector` | 1 |
| `gc_i_table-copy` | 1 |
| `gc_i_table-meta` | 1 |
| `gc_i_table-set-meta!` | 2 |
| `gc_i_table?` | 1 |
| `gc_i_table` | an even number |
| `gc_i_make-shaped-table` | 1 or more |
| `gc_i_table-ref` | 3 |
| `gc_i_table-set!` | 3 |
| `gc_i_table-has?` | 2 |
| `gc_i_table-length` | 1 |
| `gc_i_table-freeze!` | 1 |
| `gc_i_table-frozen?` | 1 |
| `gc_i_struct-fields` | 1 |
| `gc_i_struct-field-mutable?` | 2 |
| `gc_i_struct-type` | 1 |
| `gc_i_struct->list` | 1 |
| `gc_i_struct-field-writable?` | 2 |
| `gc_i_make-struct-type` | 5 |
| `gc_i_make-struct` | 1 or more |
| `gc_i_struct?` | 1 |
| `gc_i_struct-type?` | 1 |
| `gc_i_struct-derived-from?` | 2 |
| `gc_i_variant-index` | 2 |
| `gc_i_struct-ref` | 3 |
| `gc_i_struct-field` | 2 |
| `gc_i_struct-fixed-field` | 2 |
| `gc_i_struct-set!` | 4 |
| `gc_i_set-struct-field-check!` | 3 |
| `gc_i_set-struct-meta!` | 2 |
| `gc_i_struct-meta` | 1 |
| `gc_i_struct-meta-ref` | 2 |
| `gc_i_struct-field-check` | 2 |
| `gc_i_dot-ref` | 3 |
| `gc_i_dot-set!` | 4 |
| `gc_i_make-error` | 1 or more |
| `gc_i_wrong-type` | 1 or more |
| `gc_i_out-of-range` | 1 or more |
| `gc_i_error-object-message` | 1 |
| `gc_i_error-object-kind` | 1 |
| `gc_i_values` | 0 or more |
| `gc_i_taken` | 2 |
| `gc_i_procedure?` | 1 |
| `gc_i_continuation?` | 1 |
| `gc_i_coroutine?` | 1 |
| `gc_i_error-object?` | 1 |
| `gc_i_syntax-e` | 1 |
| `gc_i_syntax->datum` | 1 |
| `gc_i_datum->syntax` | 2 |
| `gc_i_bound-identifier=?` | 2 |
| `gc_i_free-identifier=?` | 2 |
| `gc_i_generate-temporaries` | 2 |
| `gc_i_make-syntax-error` | 2 or more |
| `gc_i_syntax?` | 1 |
| `gc_i_identifier?` | 1 |
| `gc_i_syntax-match` | 2 |
| `gc_i_syntax-build` | 1 or more |
| `gc_i_weak?` | 1 |
| `gc_i_ephemeron-table?` | 1 |
| `gc_i_make-weak` | 1 |
| `gc_i_weak/upgrade` | 1 |
| `gc_i_make-ephemeron-table` | 0 |
| `gc_i_ephemeron-table-ref` | 3 |
| `gc_i_ephemeron-table-set!` | 3 |
| `gc_i_ephemeron-table-delete!` | 2 |
| `gc_i_ephemeron-table-has?` | 2 |
| `gc_i_ephemeron-table-length` | 1 |
| `gc_i_ephemeron-table->vector` | 1 |
| `gc_i_eq?` | 2 |
| `gc_i_eqv?` | 2 |
| `gc_i_equal?` | 2 |
| `gc_i_box?` | 1 |
| `gc_i_not` | 1 |
| `gc_i_nil?` | 1 |
| `gc_i_none?` | 1 |
| `gc_i_void?` | 1 |
| `gc_i_type-of` | 1 |
| `gc_i_kind-index` | 1 |
| `gc_i_kind-in?` | 2 |
| `gc_i_boolean?` | 1 |
| `gc_i_external?` | 1 |
| `gc_i_void` | 0 or more |
| `gc_i_box` | 1 |
| `gc_i_unbox` | 1 |
| `gc_i_set-box!` | 2 |
| `gc_i_module-ref` | 2 |
