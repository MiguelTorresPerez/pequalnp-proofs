import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_54647
open PEqualNP.CircuitLowerBounds
def c1 : Circuit := { gates := [
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.or, [13, 8]⟩,
    ⟨GateOp.or, [14, 9]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.and, [17, 4]⟩,
    ⟨GateOp.and, [12, 10]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.and, [11, 15]⟩,
    ⟨GateOp.or, [20, 21]⟩], output := 22 }
def monoOk : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | _ => false
theorem mono_of (C : Circuit)
    (h : (C.gates.all fun g => monoOk g.op && decide (g.inputs.length ≤ 2)) = true) :
    PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  have := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  refine ⟨?_, this.2⟩
  have h1 := this.1
  cases hop : g.op <;> simp_all [monoOk]
theorem main : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (294654 : ℕ).testBit (6 * u.val + v.val)) 13 :=
  ⟨c1, mono_of c1 (by decide +kernel), by decide +kernel, by decide +kernel⟩
end PEqualNP.Outside.L_meta_54647
theorem PEqualNP.Outside.L_meta_54647 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (294654 : ℕ).testBit (6 * u.val + v.val)) 13 :=
  PEqualNP.Outside.L_meta_54647.main
