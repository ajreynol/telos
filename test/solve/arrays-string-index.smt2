; Models of arrays indexed by strings, with empty keys and repeated updates.
(set-logic ALL)
(set-option :produce-models true)
(declare-const a (Array String Int))
(assert (= (select a "key") 7))
(assert (= (select a "") 2))
(check-sat)
(get-value ((select a "key") (select a "")
  (select (store a "key" 9) "key") (select (store a "key" 9) "")))
