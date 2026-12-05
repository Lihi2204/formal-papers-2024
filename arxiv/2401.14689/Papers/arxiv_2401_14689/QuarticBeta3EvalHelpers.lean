module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.OperatorJets
public import Papers.arxiv_2401_14689.EntanglementCoeffs
public import Papers.arxiv_2401_14689.ProjectorJets
public import Papers.arxiv_2401_14689.QuadraticAndCubicCoeffs
public import Papers.arxiv_2401_14689.QuarticBeta3Aux

import Papers.arxiv_2401_14689.QuadraticCoeffsAux
import Papers.arxiv_2401_14689.CubicBeta2Aux

/-!
# Named Quartic `β₃` Addends, `psmirabilis` Symmetries, and `L` Reduction

Definitions, `*_def` lemmas, Part 1 / Part 2 groupings (`beta3Part1Sum`, `beta3Part2Sum`),
`psmirabilis` symmetry identities (`*_right`, `*Hat_eq`), and reduction `beta3TermL_eq` of the
inner-projector term `L` (`PD7.tex` L2362–2421, L2526–2538) for Proposition `expbT` (`β₃`) of
`arXiv:2401.14689`.

## Formalization notes

None in this module (see `QuarticBeta3` for minor typographical notes in `PD7.tex` L2220–2226).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

/-! ### 1. Part 1 named `β₃` addends (`Θ` through `\widehat{Vc}`, `PD7.tex` L2377–2401) -/

/-- Quartic addend `Θ = (\mathcal{B}_{0,4}^{[+2]} f₀⁻, f₂⁺)` (`PD7.tex` L2377). -/
def beta3TermTheta : ℂ :=
  sesqForm (BJetModeOp 2 0 4 2 (fEig 0 .neg (1 / 4))) (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermTheta_def :
    beta3TermTheta =
      sesqForm (BJetModeOp 2 0 4 2 (fEig 0 .neg (1 / 4)))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `I = (\mathcal{B}_{0,3}^{[+1]} \mathcal{P}[\mathcal{B}_{0,1}^{[+1]}] f₀⁻,
f₂⁺)` (`PD7.tex` L2379). -/
def beta3TermI (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 3 1 (calP 2 r [BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermI_def (r : ℝ) :
    beta3TermI r =
      sesqForm (BJetModeOp 2 0 3 1 (calP 2 r [BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4)))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `II = (\mathcal{B}_{0,3}^{[+3]} \mathcal{P}[\mathcal{B}_{0,1}^{[-1]}] f₀⁻,
f₂⁺)` (`PD7.tex` L2381). -/
def beta3TermII (r : ℝ) : ℂ :=
  sesqForm
    (BJetModeOp 2 0 3 3 (calP 2 r [BJetModeOp 2 0 1 (-1)] (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermII_def (r : ℝ) :
    beta3TermII r =
      sesqForm
        (BJetModeOp 2 0 3 3 (calP 2 r [BJetModeOp 2 0 1 (-1)] (inclYX (fEig 0 .neg (1 / 4)))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `IIIa = (\mathcal{B}_{0,2}^{[0]} (1 - P₀)
\mathcal{P}[\mathcal{B}_{0,2}^{[+2]}] f₀⁻, f₂⁺)` (`PD7.tex` L2384). -/
def beta3TermIIIa (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 2 0 ((1 - P0_Y 2 r)
    (calP 2 r [BJetModeOp 2 0 2 2] (inclYX (fEig 0 .neg (1 / 4))))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermIIIa_def (r : ℝ) :
    beta3TermIIIa r =
      sesqForm (BJetModeOp 2 0 2 0 ((1 - P0_Y 2 r)
        (calP 2 r [BJetModeOp 2 0 2 2] (inclYX (fEig 0 .neg (1 / 4))))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `IIIb = (\mathcal{B}_{0,2}^{[0]} (1 - P₀)
\mathcal{P}[\mathcal{B}_{0,1}^{[+1]}, \mathcal{B}_{0,1}^{[+1]}] f₀⁻, f₂⁺)` (`PD7.tex` L2386). -/
def beta3TermIIIb (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 2 0 ((1 - P0_Y 2 r)
    (calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4))))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermIIIb_def (r : ℝ) :
    beta3TermIIIb r =
      sesqForm (BJetModeOp 2 0 2 0 ((1 - P0_Y 2 r)
        (calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4))))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `\widehat{IIIb} = (\mathcal{B}_{0,1}^{[+1]} f₀⁻,
\mathcal{P}[\mathcal{B}_{0,1}^{[-1]}, \mathcal{B}_{0,2}^{[0]}] f₂⁺)` (`PD7.tex` L2388). -/
def beta3TermIIIbHat (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4)))
    (inclYX (calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 2 0] (inclYX (fEig 2 .pos (1 / 4)))))

theorem beta3TermIIIbHat_def (r : ℝ) :
    beta3TermIIIbHat r =
      sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
        [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 2 0] (inclYX (fEig 2 .pos (1 / 4))))) := by
  rfl

/-- Quartic addend `IVa = (\mathcal{B}_{0,2}^{[+2]} (1 - P₀)
\mathcal{P}[\mathcal{B}_{0,2}^{[0]}] f₀⁻, f₂⁺)` (`PD7.tex` L2392). -/
def beta3TermIVa (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 2 2 ((1 - P0_Y 2 r)
    (calP 2 r [BJetModeOp 2 0 2 0] (inclYX (fEig 0 .neg (1 / 4))))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermIVa_def (r : ℝ) :
    beta3TermIVa r =
      sesqForm (BJetModeOp 2 0 2 2 ((1 - P0_Y 2 r)
        (calP 2 r [BJetModeOp 2 0 2 0] (inclYX (fEig 0 .neg (1 / 4))))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `IVb = (\mathcal{B}_{0,2}^{[+2]} (1 - P₀)
\mathcal{P}[\mathcal{B}_{0,1}^{[+1]}, \mathcal{B}_{0,1}^{[-1]}] f₀⁻, f₂⁺)` (`PD7.tex` L2393). -/
def beta3TermIVb (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 2 2 ((1 - P0_Y 2 r)
    (calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)] (inclYX (fEig 0 .neg (1 / 4))))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermIVb_def (r : ℝ) :
    beta3TermIVb r =
      sesqForm (BJetModeOp 2 0 2 2 ((1 - P0_Y 2 r)
        (calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)] (inclYX (fEig 0 .neg (1 / 4))))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `\widehat{IVb} = (\mathcal{B}_{0,1}^{[-1]} f₀⁻,
\mathcal{P}[\mathcal{B}_{0,1}^{[-1]}, \mathcal{B}_{0,2}^{[-2]}] f₂⁺)` (`PD7.tex` L2396). -/
def beta3TermIVbHat (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 (-1) (fEig 0 .neg (1 / 4))) (inclYX
    (calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 2 (-2)] (inclYX (fEig 2 .pos (1 / 4)))))

theorem beta3TermIVbHat_def (r : ℝ) :
    beta3TermIVbHat r =
      sesqForm (BJetModeOp 2 0 1 (-1) (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
        [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 2 (-2)] (inclYX (fEig 2 .pos (1 / 4))))) := by
  rfl

/-- Quartic addend `IVc = (\mathcal{B}_{0,2}^{[+2]} (1 - P₀)
\mathcal{P}[\mathcal{B}_{0,1}^{[-1]}, \mathcal{B}_{0,1}^{[+1]}] f₀⁻, f₂⁺)` (`PD7.tex` L2394). -/
def beta3TermIVc (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 2 2 ((1 - P0_Y 2 r)
    (calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4))))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermIVc_def (r : ℝ) :
    beta3TermIVc r =
      sesqForm (BJetModeOp 2 0 2 2 ((1 - P0_Y 2 r)
        (calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4))))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `\widehat{IVc} = (\mathcal{B}_{0,1}^{[+1]} f₀⁻,
\mathcal{P}[\mathcal{B}_{0,1}^{[+1]}, \mathcal{B}_{0,2}^{[-2]}] f₂⁺)` (`PD7.tex` L2397). -/
def beta3TermIVcHat (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX
    (calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 2 (-2)] (inclYX (fEig 2 .pos (1 / 4)))))

theorem beta3TermIVcHat_def (r : ℝ) :
    beta3TermIVcHat r =
      sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
        [BJetModeOp 2 0 1 1, BJetModeOp 2 0 2 (-2)] (inclYX (fEig 2 .pos (1 / 4))))) := by rfl

/-- Quartic addend `Va = (\mathcal{B}_{0,1}^{[+1]} \mathcal{P}[\mathcal{B}_{0,3}^{[+1]}] f₀⁻,
f₂⁺)` (`PD7.tex` L2398). -/
def beta3TermVa (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 1 (calP 2 r [BJetModeOp 2 0 3 1] (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermVa_def (r : ℝ) :
    beta3TermVa r =
      sesqForm (BJetModeOp 2 0 1 1 (calP 2 r [BJetModeOp 2 0 3 1] (inclYX (fEig 0 .neg (1 / 4)))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `Vb = (\mathcal{B}_{0,1}^{[+1]} \mathcal{P}[\mathcal{B}_{0,2}^{[0]},
\mathcal{B}_{0,1}^{[+1]}] f₀⁻, f₂⁺)` (`PD7.tex` L2399). -/
def beta3TermVb (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 1
    (calP 2 r [BJetModeOp 2 0 2 0, BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermVb_def (r : ℝ) :
    beta3TermVb r =
      sesqForm (BJetModeOp 2 0 1 1
        (calP 2 r [BJetModeOp 2 0 2 0, BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4)))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `Vc = (\mathcal{B}_{0,2}^{[0]} f₀⁻, (1 - P₀)
\mathcal{P}[\mathcal{B}_{0,1}^{[-1]}, \mathcal{B}_{0,1}^{[-1]}] f₂⁺)` (`PD7.tex` L2400). -/
def beta3TermVc (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 2 0 (fEig 0 .neg (1 / 4))) (inclYX ((1 - P0_Y 2 r)
    (calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)] (inclYX (fEig 2 .pos (1 / 4))))))

theorem beta3TermVc_def (r : ℝ) :
    beta3TermVc r =
      sesqForm (BJetModeOp 2 0 2 0 (fEig 0 .neg (1 / 4))) (inclYX ((1 - P0_Y 2 r) (calP 2 r
        [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)] (inclYX (fEig 2 .pos (1 / 4)))))) := by
  rfl

/-- Quartic addend `\widehat{Vc} = (\mathcal{B}_{0,1}^{[+1]}
\mathcal{P}[\mathcal{B}_{0,1}^{[+1]}, \mathcal{B}_{0,2}^{[0]}] f₀⁻, f₂⁺)` (`PD7.tex` L2401). -/
def beta3TermVcHat (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 1
    (calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 2 0] (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermVcHat_def (r : ℝ) :
    beta3TermVcHat r =
      sesqForm (BJetModeOp 2 0 1 1
        (calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 2 0] (inclYX (fEig 0 .neg (1 / 4)))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- First half of the weighted `β₃` decomposition (`Θ` through `(Vc + \widehat{Vc})/2`,
`PD7.tex` L2370–2371). -/
def beta3Part1Sum (r : ℝ) : ℂ :=
  beta3TermTheta + beta3TermI r + beta3TermII r + beta3TermIIIa r +
    (1 / 2 : ℂ) * (beta3TermIIIb r + beta3TermIIIbHat r) +
    beta3TermIVa r + (1 / 2 : ℂ) * (beta3TermIVb r + beta3TermIVbHat r) +
    (1 / 2 : ℂ) * (beta3TermIVc r + beta3TermIVcHat r) +
    beta3TermVa r + beta3TermVb r + (1 / 2 : ℂ) * (beta3TermVc r + beta3TermVcHat r)

theorem beta3Part1Sum_def (r : ℝ) :
    beta3Part1Sum r =
      beta3TermTheta + beta3TermI r + beta3TermII r + beta3TermIIIa r +
        (1 / 2 : ℂ) * (beta3TermIIIb r + beta3TermIIIbHat r) +
        beta3TermIVa r + (1 / 2 : ℂ) * (beta3TermIVb r + beta3TermIVbHat r) +
        (1 / 2 : ℂ) * (beta3TermIVc r + beta3TermIVcHat r) +
        beta3TermVa r + beta3TermVb r + (1 / 2 : ℂ) * (beta3TermVc r + beta3TermVcHat r) := by rfl

/-! ### 2. Part 2 named `β₃` addends (`Vd` through `L`, `PD7.tex` L2362–2366, L2402–2420) -/

/-- Quartic addend `Vd = (\mathcal{B}_{0,1}^{[+1]} \mathcal{P}[\mathcal{B}_{0,2}^{[+2]},
\mathcal{B}_{0,1}^{[-1]}] f₀⁻, f₂⁺)` (`PD7.tex` L2402). -/
def beta3TermVd (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 1
    (calP 2 r [BJetModeOp 2 0 2 2, BJetModeOp 2 0 1 (-1)] (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermVd_def (r : ℝ) :
    beta3TermVd r =
      sesqForm (BJetModeOp 2 0 1 1
        (calP 2 r [BJetModeOp 2 0 2 2, BJetModeOp 2 0 1 (-1)] (inclYX (fEig 0 .neg (1 / 4)))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `Ve = (\mathcal{B}_{0,2}^{[+2]} f₀⁻, (1 - P₀)
\mathcal{P}[\mathcal{B}_{0,1}^{[+1]}, \mathcal{B}_{0,1}^{[-1]}] f₂⁺)` (`PD7.tex` L2403). -/
def beta3TermVe (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 2 2 (fEig 0 .neg (1 / 4))) (inclYX ((1 - P0_Y 2 r)
    (calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)] (inclYX (fEig 2 .pos (1 / 4))))))

theorem beta3TermVe_def (r : ℝ) :
    beta3TermVe r =
      sesqForm (BJetModeOp 2 0 2 2 (fEig 0 .neg (1 / 4))) (inclYX ((1 - P0_Y 2 r) (calP 2 r
        [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)] (inclYX (fEig 2 .pos (1 / 4)))))) := by rfl

/-- Quartic addend `\widehat{Ve} = (\mathcal{B}_{0,1}^{[+1]}
\mathcal{P}[\mathcal{B}_{0,1}^{[-1]}, \mathcal{B}_{0,2}^{[+2]}] f₀⁻, f₂⁺)` (`PD7.tex` L2404). -/
def beta3TermVeHat (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 1
    (calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 2 2] (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermVeHat_def (r : ℝ) :
    beta3TermVeHat r =
      sesqForm (BJetModeOp 2 0 1 1
        (calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 2 2] (inclYX (fEig 0 .neg (1 / 4)))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `Vf = (\mathcal{B}_{0,1}^{[+1]} \mathcal{P}[\mathcal{B}_{0,1}^{[-1]},
\mathcal{B}_{0,1}^{[+1]}, \mathcal{B}_{0,1}^{[+1]}] f₀⁻, f₂⁺)` (`PD7.tex` L2406). -/
def beta3TermVf (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 1 (calP 2 r
    [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1]
    (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermVf_def (r : ℝ) :
    beta3TermVf r =
      sesqForm (BJetModeOp 2 0 1 1 (calP 2 r
        [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1]
        (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `Vg = (\mathcal{B}_{0,1}^{[+1]} \mathcal{P}[\mathcal{B}_{0,1}^{[+1]},
\mathcal{B}_{0,1}^{[-1]}, \mathcal{B}_{0,1}^{[+1]}] f₀⁻, f₂⁺)` (`PD7.tex` L2407). -/
def beta3TermVg (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 1 (calP 2 r
    [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1]
    (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermVg_def (r : ℝ) :
    beta3TermVg r =
      sesqForm (BJetModeOp 2 0 1 1 (calP 2 r
        [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1]
        (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `Vh = (\mathcal{B}_{0,1}^{[+1]} \mathcal{P}[\mathcal{B}_{0,1}^{[+1]},
\mathcal{B}_{0,1}^{[+1]}, \mathcal{B}_{0,1}^{[-1]}] f₀⁻, f₂⁺)` (`PD7.tex` L2408). -/
def beta3TermVh (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 1 (calP 2 r
    [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)]
    (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermVh_def (r : ℝ) :
    beta3TermVh r =
      sesqForm (BJetModeOp 2 0 1 1 (calP 2 r
        [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)]
        (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `VIa = (\mathcal{B}_{0,1}^{[-1]} \mathcal{P}[\mathcal{B}_{0,3}^{[+3]}] f₀⁻,
f₂⁺)` (`PD7.tex` L2409). -/
def beta3TermVIa (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 (-1) (calP 2 r [BJetModeOp 2 0 3 3] (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermVIa_def (r : ℝ) :
    beta3TermVIa r =
      sesqForm
        (BJetModeOp 2 0 1 (-1) (calP 2 r [BJetModeOp 2 0 3 3] (inclYX (fEig 0 .neg (1 / 4)))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `VIb = (\mathcal{B}_{0,1}^{[-1]} \mathcal{P}[\mathcal{B}_{0,2}^{[+2]},
\mathcal{B}_{0,1}^{[+1]}] f₀⁻, f₂⁺)` (`PD7.tex` L2412). -/
def beta3TermVIb (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 (-1)
    (calP 2 r [BJetModeOp 2 0 2 2, BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermVIb_def (r : ℝ) :
    beta3TermVIb r =
      sesqForm (BJetModeOp 2 0 1 (-1)
        (calP 2 r [BJetModeOp 2 0 2 2, BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4)))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `VIc = (\mathcal{B}_{0,2}^{[+2]} f₀⁻, (1 - P₀)
\mathcal{P}[\mathcal{B}_{0,1}^{[-1]}, \mathcal{B}_{0,1}^{[+1]}] f₂⁺)` (`PD7.tex` L2413). -/
def beta3TermVIc (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 2 2 (fEig 0 .neg (1 / 4))) (inclYX ((1 - P0_Y 2 r)
    (calP 2 r [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1] (inclYX (fEig 2 .pos (1 / 4))))))

theorem beta3TermVIc_def (r : ℝ) :
    beta3TermVIc r =
      sesqForm (BJetModeOp 2 0 2 2 (fEig 0 .neg (1 / 4))) (inclYX ((1 - P0_Y 2 r) (calP 2 r
        [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1] (inclYX (fEig 2 .pos (1 / 4)))))) := by rfl

/-- Quartic addend `\widehat{VIc} = (\mathcal{B}_{0,1}^{[-1]}
\mathcal{P}[\mathcal{B}_{0,1}^{[+1]}, \mathcal{B}_{0,2}^{[+2]}] f₀⁻, f₂⁺)` (`PD7.tex` L2415). -/
def beta3TermVIcHat (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 (-1)
    (calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 2 2] (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermVIcHat_def (r : ℝ) :
    beta3TermVIcHat r =
      sesqForm (BJetModeOp 2 0 1 (-1)
        (calP 2 r [BJetModeOp 2 0 1 1, BJetModeOp 2 0 2 2] (inclYX (fEig 0 .neg (1 / 4)))))
        (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic addend `VId = (\mathcal{B}_{0,1}^{[-1]} \mathcal{P}[\mathcal{B}_{0,1}^{[+1]},
\mathcal{B}_{0,1}^{[+1]}, \mathcal{B}_{0,1}^{[+1]}] f₀⁻, f₂⁺)` (`PD7.tex` L2420). -/
def beta3TermVId (r : ℝ) : ℂ :=
  sesqForm (BJetModeOp 2 0 1 (-1) (calP 2 r
    [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4)))))
    (inclYX (fEig 2 .pos (1 / 4)))

theorem beta3TermVId_def (r : ℝ) :
    beta3TermVId r =
      sesqForm (BJetModeOp 2 0 1 (-1) (calP 2 r
        [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1]
        (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4))) := by rfl

/-- Quartic inner-projector remainder `\mathbf{L}` (`def:ellone`, `PD7.tex` L2362–2366). -/
def beta3TermL (r : ℝ) : ℂ :=
  -(1 / 2 : ℂ) *
    (sesqForm (BJetModeOp 2 0 1 1 (PJetModeXY 2 r 0 1 1
      (inclYX (P0_Y 2 r (PJetModeXY 2 r 0 2 0 (inclYX (fEig 0 .neg (1 / 4))))))))
      (inclYX (fEig 2 .pos (1 / 4))) +
    sesqForm (BJetModeOp 2 0 1 (-1) (PJetModeXY 2 r 0 1 1
      (inclYX (P0_Y 2 r (PJetModeXY 2 r 0 2 2 (inclYX (fEig 0 .neg (1 / 4))))))))
      (inclYX (fEig 2 .pos (1 / 4))) +
    sesqForm (BJetModeOp 2 0 1 1 (PJetModeXY 2 r 0 1 (-1)
      (inclYX (P0_Y 2 r (PJetModeXY 2 r 0 2 2 (inclYX (fEig 0 .neg (1 / 4))))))))
      (inclYX (fEig 2 .pos (1 / 4))) +
    sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX (PJetModeXY 2 r 0 1 (-1)
      (inclYX (P0_Y 2 r (PJetModeXY 2 r 0 2 0 (inclYX (fEig 2 .pos (1 / 4)))))))) +
    sesqForm (BJetModeOp 2 0 1 (-1) (fEig 0 .neg (1 / 4))) (inclYX (PJetModeXY 2 r 0 1 (-1)
      (inclYX (P0_Y 2 r (PJetModeXY 2 r 0 2 (-2) (inclYX (fEig 2 .pos (1 / 4)))))))) +
    sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX (PJetModeXY 2 r 0 1 1
      (inclYX (P0_Y 2 r (PJetModeXY 2 r 0 2 (-2) (inclYX (fEig 2 .pos (1 / 4)))))))))

theorem beta3TermL_def (r : ℝ) :
    beta3TermL r =
      -(1 / 2 : ℂ) *
        (sesqForm (BJetModeOp 2 0 1 1 (PJetModeXY 2 r 0 1 1
          (inclYX (P0_Y 2 r (PJetModeXY 2 r 0 2 0 (inclYX (fEig 0 .neg (1 / 4))))))))
          (inclYX (fEig 2 .pos (1 / 4))) +
        sesqForm (BJetModeOp 2 0 1 (-1) (PJetModeXY 2 r 0 1 1
          (inclYX (P0_Y 2 r (PJetModeXY 2 r 0 2 2 (inclYX (fEig 0 .neg (1 / 4))))))))
          (inclYX (fEig 2 .pos (1 / 4))) +
        sesqForm (BJetModeOp 2 0 1 1 (PJetModeXY 2 r 0 1 (-1)
          (inclYX (P0_Y 2 r (PJetModeXY 2 r 0 2 2 (inclYX (fEig 0 .neg (1 / 4))))))))
          (inclYX (fEig 2 .pos (1 / 4))) +
        sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX (PJetModeXY 2 r 0 1 (-1)
          (inclYX (P0_Y 2 r (PJetModeXY 2 r 0 2 0 (inclYX (fEig 2 .pos (1 / 4)))))))) +
        sesqForm (BJetModeOp 2 0 1 (-1) (fEig 0 .neg (1 / 4))) (inclYX (PJetModeXY 2 r 0 1 (-1)
          (inclYX (P0_Y 2 r (PJetModeXY 2 r 0 2 (-2) (inclYX (fEig 2 .pos (1 / 4)))))))) +
        sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX (PJetModeXY 2 r 0 1 1
          (inclYX (P0_Y 2 r (PJetModeXY 2 r 0 2 (-2) (inclYX (fEig 2 .pos (1 / 4))))))))) := by
  rfl

/-- Second half of the weighted `β₃` decomposition (`Vd` through `L`, `PD7.tex` L2371–2372). -/
def beta3Part2Sum (r : ℝ) : ℂ :=
  beta3TermVd r + (1 / 2 : ℂ) * (beta3TermVe r + beta3TermVeHat r) +
    beta3TermVf r + beta3TermVg r + beta3TermVh r +
    beta3TermVIa r + beta3TermVIb r + (1 / 2 : ℂ) * (beta3TermVIc r + beta3TermVIcHat r) +
    beta3TermVId r + beta3TermL r

theorem beta3Part2Sum_def (r : ℝ) :
    beta3Part2Sum r =
      beta3TermVd r + (1 / 2 : ℂ) * (beta3TermVe r + beta3TermVeHat r) +
        beta3TermVf r + beta3TermVg r + beta3TermVh r +
        beta3TermVIa r + beta3TermVIb r + (1 / 2 : ℂ) * (beta3TermVIc r + beta3TermVIcHat r) +
        beta3TermVId r + beta3TermL r := by rfl

/-! ### 3. `psmirabilis` symmetry identities and `beta3TermL_eq` -/

private theorem psmirabilis_two {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ) :
    sesqForm (BJetModeOp 2 i₁ n₁ κ₁ (calP 2 r [BJetModeOp 2 i₂ n₂ κ₂]
        (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4))) =
      sesqForm (BJetModeOp 2 i₂ n₂ κ₂ (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
        [BJetModeOp 2 i₁ n₁ (-κ₁)] (inclYX (fEig 2 .pos (1 / 4))))) := by
  have hp := psmirabilis hr [((i₁, n₁), κ₁), ((i₂, n₂), κ₂)] (by simp)
    omegaVal_zero_neg_eq_two_pos muBar_two_not_mem_range_int
  simpa only [muBar_two, List.head_cons, List.tail_cons, List.map_cons, List.map_nil,
    List.getLast_cons_cons, List.getLast_singleton, List.dropLast_cons_cons,
    List.dropLast_singleton, List.reverse_singleton] using hp

private theorem psmirabilis_three {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ) (i₃ n₃ : ℕ) (κ₃ : ℤ) :
    sesqForm (BJetModeOp 2 i₁ n₁ κ₁ (calP 2 r [BJetModeOp 2 i₂ n₂ κ₂, BJetModeOp 2 i₃ n₃ κ₃]
        (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4))) =
      sesqForm (BJetModeOp 2 i₃ n₃ κ₃ (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
        [BJetModeOp 2 i₂ n₂ (-κ₂), BJetModeOp 2 i₁ n₁ (-κ₁)]
        (inclYX (fEig 2 .pos (1 / 4))))) := by
  have hp := psmirabilis hr [((i₁, n₁), κ₁), ((i₂, n₂), κ₂), ((i₃, n₃), κ₃)] (by simp)
    omegaVal_zero_neg_eq_two_pos muBar_two_not_mem_range_int
  simpa only [muBar_two, List.head_cons, List.tail_cons, List.map_cons, List.map_nil,
    List.getLast_cons_cons, List.getLast_singleton, List.dropLast_cons_cons,
    List.dropLast_singleton, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append] using hp

private theorem psmirabilis_three_hat_left {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ) (i₃ n₃ : ℕ) (κ₃ : ℤ) :
    sesqForm (BJetModeOp 2 i₃ n₃ κ₃ (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
        [BJetModeOp 2 i₂ n₂ (-κ₂), BJetModeOp 2 i₁ n₁ (-κ₁)] (inclYX (fEig 2 .pos (1 / 4))))) =
      sesqForm (BJetModeOp 2 i₁ n₁ κ₁ ((1 - P0_Y 2 r) (calP 2 r
        [BJetModeOp 2 i₂ n₂ κ₂, BJetModeOp 2 i₃ n₃ κ₃] (inclYX (fEig 0 .neg (1 / 4))))))
        (inclYX (fEig 2 .pos (1 / 4))) +
      sesqForm (BJetModeOp 2 i₁ n₁ κ₁ (P0_Y 2 r (calP 2 r
        [BJetModeOp 2 i₂ n₂ κ₂, BJetModeOp 2 i₃ n₃ κ₃] (inclYX (fEig 0 .neg (1 / 4))))))
        (inclYX (fEig 2 .pos (1 / 4))) := by
  rw [← psmirabilis_three hr, sub_apply, one_apply_eq_self, ← sesqForm_add_left,
    ← map_add, sub_add_cancel]

private theorem psmirabilis_three_hat_right {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ) (i₃ n₃ : ℕ) (κ₃ : ℤ) :
    sesqForm (BJetModeOp 2 i₁ n₁ κ₁ (calP 2 r [BJetModeOp 2 i₂ n₂ κ₂, BJetModeOp 2 i₃ n₃ κ₃]
        (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4))) =
      sesqForm (BJetModeOp 2 i₃ n₃ κ₃ (fEig 0 .neg (1 / 4))) (inclYX ((1 - P0_Y 2 r) (calP 2 r
        [BJetModeOp 2 i₂ n₂ (-κ₂), BJetModeOp 2 i₁ n₁ (-κ₁)] (inclYX (fEig 2 .pos (1 / 4)))))) +
      sesqForm (BJetModeOp 2 i₃ n₃ κ₃ (fEig 0 .neg (1 / 4))) (inclYX (P0_Y 2 r (calP 2 r
        [BJetModeOp 2 i₂ n₂ (-κ₂), BJetModeOp 2 i₁ n₁ (-κ₁)] (inclYX (fEig 2 .pos (1 / 4)))))) :=
  by
  rw [psmirabilis_three hr, sub_apply, one_apply_eq_self, ← sesqForm_add_right,
    ← map_add, sub_add_cancel]

private theorem psmirabilis_four {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (i₁ n₁ : ℕ) (κ₁ : ℤ) (i₂ n₂ : ℕ) (κ₂ : ℤ)
    (i₃ n₃ : ℕ) (κ₃ : ℤ) (i₄ n₄ : ℕ) (κ₄ : ℤ) :
    sesqForm (BJetModeOp 2 i₁ n₁ κ₁ (calP 2 r
        [BJetModeOp 2 i₂ n₂ κ₂, BJetModeOp 2 i₃ n₃ κ₃, BJetModeOp 2 i₄ n₄ κ₄]
        (inclYX (fEig 0 .neg (1 / 4))))) (inclYX (fEig 2 .pos (1 / 4))) =
      sesqForm (BJetModeOp 2 i₄ n₄ κ₄ (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
        [BJetModeOp 2 i₃ n₃ (-κ₃), BJetModeOp 2 i₂ n₂ (-κ₂), BJetModeOp 2 i₁ n₁ (-κ₁)]
        (inclYX (fEig 2 .pos (1 / 4))))) := by
  have hp := psmirabilis hr
    [((i₁, n₁), κ₁), ((i₂, n₂), κ₂), ((i₃, n₃), κ₃), ((i₄, n₄), κ₄)]
    (by simp) omegaVal_zero_neg_eq_two_pos muBar_two_not_mem_range_int
  simpa only [muBar_two, List.head_cons, List.tail_cons, List.map_cons, List.map_nil,
    List.getLast_cons_cons, List.getLast_singleton, List.dropLast_cons_cons,
    List.dropLast_singleton, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] using hp

theorem beta3TermI_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermI r = sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4)))
      (inclYX (calP 2 r [BJetModeOp 2 0 3 (-1)] (inclYX (fEig 2 .pos (1 / 4))))) :=
  psmirabilis_two hr 0 3 1 0 1 1

theorem beta3TermII_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermII r = sesqForm (BJetModeOp 2 0 1 (-1) (fEig 0 .neg (1 / 4)))
      (inclYX (calP 2 r [BJetModeOp 2 0 3 (-3)] (inclYX (fEig 2 .pos (1 / 4))))) :=
  psmirabilis_two hr 0 3 3 0 1 (-1)

theorem beta3TermIIIa_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermIIIa r = sesqForm (BJetModeOp 2 0 2 2 (fEig 0 .neg (1 / 4)))
      (inclYX ((1 - P0_Y 2 r)
        (calP 2 r [BJetModeOp 2 0 2 0] (inclYX (fEig 2 .pos (1 / 4)))))) := by
  rw [beta3TermIIIa_def, sub_apply, one_apply_eq_self, (beta2_aux1 hr).2.2.1, sub_zero,
    psmirabilis_two hr 0 2 0 0 2 2, neg_zero, sub_apply, one_apply_eq_self,
    (beta2_aux1 hr).2.1, sub_zero]

theorem beta3TermIIIbHat_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermIIIbHat r = beta3TermIIIb r +
      sesqForm (BJetModeOp 2 0 2 0 (P0_Y 2 r (calP 2 r
        [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4))))))
        (inclYX (fEig 2 .pos (1 / 4))) := by
  simpa only [neg_zero, beta3TermIIIbHat_def, beta3TermIIIb_def] using
    psmirabilis_three_hat_left hr 0 2 0 0 1 1 0 1 1

theorem beta3TermIVa_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermIVa r = sesqForm (BJetModeOp 2 0 2 0 (fEig 0 .neg (1 / 4)))
      (inclYX ((1 - P0_Y 2 r)
        (calP 2 r [BJetModeOp 2 0 2 (-2)] (inclYX (fEig 2 .pos (1 / 4)))))) := by
  rw [beta3TermIVa_def, sub_apply, one_apply_eq_self, (beta2_aux1 hr).2.2.2, sub_zero,
    psmirabilis_two hr 0 2 2 0 2 0, sub_apply, one_apply_eq_self, (beta2_aux1 hr).1, sub_zero]

theorem beta3TermIVbHat_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermIVbHat r = beta3TermIVb r +
      sesqForm (BJetModeOp 2 0 2 2 (P0_Y 2 r (calP 2 r
        [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)] (inclYX (fEig 0 .neg (1 / 4))))))
        (inclYX (fEig 2 .pos (1 / 4))) :=
  psmirabilis_three_hat_left hr 0 2 2 0 1 1 0 1 (-1)

theorem beta3TermIVcHat_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermIVcHat r = beta3TermIVc r +
      sesqForm (BJetModeOp 2 0 2 2 (P0_Y 2 r (calP 2 r
        [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1] (inclYX (fEig 0 .neg (1 / 4))))))
        (inclYX (fEig 2 .pos (1 / 4))) := by
  simpa only [neg_neg, beta3TermIVcHat_def, beta3TermIVc_def] using
    psmirabilis_three_hat_left hr 0 2 2 0 1 (-1) 0 1 1

theorem beta3TermVa_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVa r = sesqForm (BJetModeOp 2 0 3 1 (fEig 0 .neg (1 / 4)))
      (inclYX (calP 2 r [BJetModeOp 2 0 1 (-1)] (inclYX (fEig 2 .pos (1 / 4))))) :=
  psmirabilis_two hr 0 1 1 0 3 1

theorem beta3TermVb_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVb r = sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX
      (calP 2 r [BJetModeOp 2 0 2 0, BJetModeOp 2 0 1 (-1)] (inclYX (fEig 2 .pos (1 / 4))))) := by
  simpa only [neg_zero, beta3TermVb_def] using psmirabilis_three hr 0 1 1 0 2 0 0 1 1

theorem beta3TermVcHat_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVcHat r = beta3TermVc r +
      sesqForm (BJetModeOp 2 0 2 0 (fEig 0 .neg (1 / 4))) (inclYX (P0_Y 2 r (calP 2 r
        [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)] (inclYX (fEig 2 .pos (1 / 4)))))) := by
  simpa only [neg_zero, beta3TermVcHat_def, beta3TermVc_def] using
    psmirabilis_three_hat_right hr 0 1 1 0 1 1 0 2 0

theorem beta3TermVd_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVd r = sesqForm (BJetModeOp 2 0 1 (-1) (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
      [BJetModeOp 2 0 2 (-2), BJetModeOp 2 0 1 (-1)] (inclYX (fEig 2 .pos (1 / 4))))) :=
  psmirabilis_three hr 0 1 1 0 2 2 0 1 (-1)

theorem beta3TermVeHat_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVeHat r = beta3TermVe r +
      sesqForm (BJetModeOp 2 0 2 2 (fEig 0 .neg (1 / 4))) (inclYX (P0_Y 2 r (calP 2 r
        [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)] (inclYX (fEig 2 .pos (1 / 4)))))) := by
  simpa only [neg_neg, beta3TermVeHat_def, beta3TermVe_def] using
    psmirabilis_three_hat_right hr 0 1 1 0 1 (-1) 0 2 2

theorem beta3TermVf_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVf r = sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
      [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1)]
      (inclYX (fEig 2 .pos (1 / 4))))) := by
  simpa only [neg_neg, beta3TermVf_def] using psmirabilis_four hr 0 1 1 0 1 (-1) 0 1 1 0 1 1

theorem beta3TermVg_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVg r = sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
      [BJetModeOp 2 0 1 1, BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)]
      (inclYX (fEig 2 .pos (1 / 4))))) := by
  simpa only [neg_neg, beta3TermVg_def] using psmirabilis_four hr 0 1 1 0 1 1 0 1 (-1) 0 1 1

theorem beta3TermVh_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVh r = sesqForm (BJetModeOp 2 0 1 (-1) (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
      [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1)]
      (inclYX (fEig 2 .pos (1 / 4))))) :=
  psmirabilis_four hr 0 1 1 0 1 1 0 1 1 0 1 (-1)

theorem beta3TermVIa_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVIa r = sesqForm (BJetModeOp 2 0 3 3 (fEig 0 .neg (1 / 4)))
      (inclYX (calP 2 r [BJetModeOp 2 0 1 1] (inclYX (fEig 2 .pos (1 / 4))))) := by
  simpa only [neg_neg, beta3TermVIa_def] using psmirabilis_two hr 0 1 (-1) 0 3 3

theorem beta3TermVIb_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVIb r = sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
      [BJetModeOp 2 0 2 (-2), BJetModeOp 2 0 1 1] (inclYX (fEig 2 .pos (1 / 4))))) := by
  simpa only [neg_neg, beta3TermVIb_def] using psmirabilis_three hr 0 1 (-1) 0 2 2 0 1 1

theorem beta3TermVIcHat_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVIcHat r = beta3TermVIc r +
      sesqForm (BJetModeOp 2 0 2 2 (fEig 0 .neg (1 / 4))) (inclYX (P0_Y 2 r (calP 2 r
        [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1] (inclYX (fEig 2 .pos (1 / 4)))))) := by
  simpa only [neg_neg, beta3TermVIcHat_def, beta3TermVIc_def] using
    psmirabilis_three_hat_right hr 0 1 (-1) 0 1 1 0 2 2

theorem beta3TermVId_right {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermVId r = sesqForm (BJetModeOp 2 0 1 1 (fEig 0 .neg (1 / 4))) (inclYX (calP 2 r
      [BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 (-1), BJetModeOp 2 0 1 1]
      (inclYX (fEig 2 .pos (1 / 4))))) := by
  simpa only [neg_neg, beta3TermVId_def] using psmirabilis_four hr 0 1 (-1) 0 1 1 0 1 1 0 1 1

/-- Exact expansion (`lastterm`, `PD7.tex` L2526–2538) of `\mathbf{L}` in terms of `ζ₁..ζ₄`
and the quadratic addends `Ab, Ac, Bb, Cb, Cc`. -/
theorem beta3TermL_eq {r : ℝ} (hr : IsSeparatingRadius 2 r) :
    beta3TermL r =
      -(1 / 2 : ℂ) *
        (beta3Zeta3 r * coeffBb r + beta3Zeta1 r * coeffAc r + beta3Zeta1 r * coeffAb r +
          star (beta3Zeta4 r) * coeffBb r + star (beta3Zeta2 r) * coeffCb r +
          star (beta3Zeta2 r) * coeffCc r) := by
  have hp4 := psmirabilis_B01 hr 1 1 omegaVal_zero_neg_eq_two_pos
  have hp5 := psmirabilis_B01 hr 1 (-1) (rfl : omegaVal 0 .neg (muBar 2) = _)
  have hp6 := psmirabilis_B01 hr (-1) 1 (rfl : omegaVal 0 .neg (muBar 2) = _)
  rw [neg_neg] at hp6
  rw [beta3TermL_def, P0_Y_PJetModeXY_zero_two_zero_neg hr,
    P0_Y_PJetModeXY_zero_two_two_neg hr, P0_Y_PJetModeXY_zero_two_zero_pos hr,
    P0_Y_PJetModeXY_zero_two_neg_two_pos hr]
  simp only [map_smul, sesqForm_smul_left, sesqForm_smul_right,
    ← coeffBb_def, ← coeffAc_def, ← coeffAb_def]
  rw [← hp4, ← hp5, ← hp6, ← coeffBb_def, ← coeffCb_def, ← coeffCc_def]

end Papers.arxiv_2401_14689

end
