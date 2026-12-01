import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_115975
open PEqualNP.CircuitLowerBounds
def c1 : Circuit where
  gates := [
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.and, [8, 9]⟩]
  output := 10
def gkCode : PEqualNP.CircuitLowerBounds.GateOp → ℕ
  | PEqualNP.CircuitLowerBounds.GateOp.and => 0
  | PEqualNP.CircuitLowerBounds.GateOp.or => 1
  | PEqualNP.CircuitLowerBounds.GateOp.not => 2
  | PEqualNP.CircuitLowerBounds.GateOp.mod _ => 3
  | PEqualNP.CircuitLowerBounds.GateOp.maj => 4
theorem gk_and (o : PEqualNP.CircuitLowerBounds.GateOp) : o = PEqualNP.CircuitLowerBounds.GateOp.and ↔ gkCode o = 0 :=
  ⟨by rintro rfl; rfl, fun h => by cases o <;> first | rfl | simp [gkCode] at h⟩
theorem gk_or (o : PEqualNP.CircuitLowerBounds.GateOp) : o = PEqualNP.CircuitLowerBounds.GateOp.or ↔ gkCode o = 1 :=
  ⟨by rintro rfl; rfl, fun h => by cases o <;> first | rfl | simp [gkCode] at h⟩
theorem gk_not (o : PEqualNP.CircuitLowerBounds.GateOp) : o = PEqualNP.CircuitLowerBounds.GateOp.not ↔ gkCode o = 2 :=
  ⟨by rintro rfl; rfl, fun h => by cases o <;> first | rfl | simp [gkCode] at h⟩
theorem fan : PEqualNP.MetaComplexity.FanInTwo c1 := by
  simp only [PEqualNP.MetaComplexity.FanInTwo, Set.mem_insert_iff, Set.mem_singleton_iff, gk_and, gk_or, gk_not]
  decide +kernel
theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 5 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (282 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨c1, fan, by decide, by decide +kernel⟩
end PEqualNP.Outside.L_meta_115975
theorem PEqualNP.Outside.L_meta_115975 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 5 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (282 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_115975.main
