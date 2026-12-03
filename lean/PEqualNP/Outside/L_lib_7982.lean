import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_7982 :
  let ways := fun (keep : Bool) (a b c : Fin 3) => ((List.range 81).filter (fun k => (5 : Nat).testBit c.val && (3 : Nat).testBit ((k / 9) % 3) && (5 : Nat).testBit ((k / 27) % 3) && (a.val != ((k / 1) % 3)) && (a.val != ((k / 9) % 3)) && (!keep || (b.val != ((k / 1) % 3))) && (b.val != ((k / 3) % 3)) && (b.val != ((k / 27) % 3)) && (c.val != ((k / 3) % 3)) && (c.val != ((k / 27) % 3)) && (((k / 1) % 3) != ((k / 3) % 3)) && (((k / 1) % 3) != ((k / 9) % 3)))).length; ∀ a b c : Fin 3, ways true a b c = ([1,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,0,2] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 ∧ ways false a b c = ([1,0,0,0,0,1,0,0,2,1,0,0,0,0,1,0,0,2,3,0,0,2,0,1,0,0,2] : List Nat).getD (9 * a.val + 3 * b.val + c.val) 0 := by
  decide
