import BruteFrameGrid

/-! Optional executable checks of the exhaustive loops at tiny dimensions.
These examples test the implementation outside the asymptotic hypotheses. -/

open ExplicitRIP.SignAlgorithm ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.SignAlgorithm.Brute.Smoke

def earlier : Fin 2 → Seeds (Fin 1) (Fin 1) (Fin 1) := fun g _ _ ↦ decide (g = 1)
def fixed : Partial (Fin 1) (Fin 1) (Fin 1) := fun _ _ ↦ some true

-- One Gram grid has 17 points. The two supports per block give
-- (1 + 17)^2 assignments, and each assignment has two masks.
#guard trials (Fin 1) (Fin 1) == 324
#guard scan earlier 1 fixed == (count earlier 1 fixed, 2626)
#guard scan earlier 1 (fun _ _ ↦ none) == (0, 2626)
#guard (oneGroup earlier 1).2 == 5252

-- The two-group list contributes two Gram terms and only one cross term.
#guard (collect (Fin 1) (Fin 1) (Fin 1) 1 ([0, 1] : List (Fin 2))).2 == 2728
#guard total (Fin 1) (Fin 1) (Fin 1) 2 == 2728

-- At j = 0 there are 12 first-stage tests and 68 second-stage tests.
#guard (BruteFrame.generate 0).2 == 80
#guard BruteFrame.tests 0 == 80
#guard BruteFrame.arrays 0 == 2

-- The two-dimensional grid tries 33 coordinates at the first depth,
-- keeps 23, then tries another 23 * 33. Only 405 full vectors survive.
#guard BruteFrame.extensions (indices (Fin 2)) == 792
#guard (grid (Fin 2)).card == 405
#guard BruteFrame.setup 0 == 114

end ExplicitRIP.SignAlgorithm.Brute.Smoke
