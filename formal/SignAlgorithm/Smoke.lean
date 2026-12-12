import SignAlgorithmFrame

/-! Optional executable checks. These small dimensions only test the
enumerators and integer recurrences. They do not satisfy the RIP hypotheses. -/

open Finset ExplicitRIP.SignAlgorithm
open ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.SignAlgorithm.Smoke

def f : Fin 2 ≃ (Fin 1 → Bool) :=
  (finCongr (show 2 = 2^1 by rfl)).trans (finFunctionFinEquiv.symm.trans
    (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv))

def b : Partial (Fin 2) (Fin 2) (Fin 1) := fun n p ↦ if n = 0 ∧ p.1 = 1 then some true else none
def t : Seeds (Fin 2) (Fin 2) (Fin 1) := fun n p ↦ decide (n = p.1)
def z : Fin 2 × Fin 1 → ℤ := fun p ↦ 1 + p.1.val
def u : Fin 2 → Fin 1 → ℤ := fun i _ ↦ if i = 0 then 2 else -1
def v : Fin 2 → Fin 1 → ℤ := fun i _ ↦ if i = 0 then -1 else 0
def w (a : ℤ × ℕ) : ℕ := (a.1+3).natAbs^3 + 2*a.2
def r (a : ℤ) : ℕ := (a + 3).natAbs^2

#guard (firstCandidates (Fin 2) (Fin 2)).length == 16
#guard firstPass f (firstSigns (Fin 2) f)
#guard (grid (Fin 1)).card == 17
#guard (pairGrid (Fin 2) (Fin 1)).card == 405
#guard Hist.read (gramHist b z) r == 656
#guard Hist.read (gramHist b z) r == ∑ x, r (gramInt (fill b x) z)
#guard Hist.read (maskHist b t u v) w == 25008
#guard Hist.read (maskHist b t u v) w == ∑ x, ∑ M, w (crossInt (fill b x) t M u v,M.card)
#guard Hist.read (gramHist b z) (fun _ ↦ 1) == 16
#guard Hist.read (maskHist b t u v) (fun _ ↦ 1) == 256
#guard secondTable 0 (⟨0,by decide⟩,⟨0,by decide⟩) ⟨0,by decide⟩ (0,⟨0,by decide⟩) == false
#guard (chooseNext (fun _ : Fin 1 ↦ (fun _ _ ↦ true : Seeds (Fin 1) (Fin 1) (Fin 1))) 1)
  0 (0,0) == false

end ExplicitRIP.SignAlgorithm.Smoke
