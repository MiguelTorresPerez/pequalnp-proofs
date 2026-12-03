import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7856 :
  let feasible := fun (a b c : Fin 3) => (List.range 81).any (fun k => (6 : Nat).testBit ((k / 1) % 3) && (5 : Nat).testBit ((k / 3) % 3) && (a.val != b.val) && (a.val != ((k / 3) % 3)) && (a.val != ((k / 9) % 3)) && (b.val != ((k / 9) % 3)) && (c.val != ((k / 1) % 3)) && (c.val != ((k / 3) % 3)) && (c.val != ((k / 9) % 3)) && (c.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 9) % 3))); ∀ a b c : Fin 3, feasible a b c = (12780104 : Nat).testBit (9 * a.val + 3 * b.val + c.val) := by
  decide
