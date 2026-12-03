import PEqualNP.Defs

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem PEqualNP.Outside.L_lib_7722 :
  let fits := fun (keep : Bool) (a b : Fin 3) => ∃ x2 x3 x4 x5 x6 : Fin 3, (6 : Nat).testBit a.val = true ∧ (6 : Nat).testBit x2.val = true ∧ (3 : Nat).testBit x5.val = true ∧ a ≠ x2 ∧ a ≠ x3 ∧ a ≠ x6 ∧ (keep = false ∨ b ≠ x2) ∧ b ≠ x5 ∧ x3 ≠ x4 ∧ x3 ≠ x5 ∧ x4 ≠ x6; ∀ a b : Fin 3, (fits true a b ↔ (344 : Nat).testBit (3 * a.val + b.val) = true) ∧ ((fits false a b ∧ ¬ fits true a b) ↔ (160 : Nat).testBit (3 * a.val + b.val) = true) := by
  decide
