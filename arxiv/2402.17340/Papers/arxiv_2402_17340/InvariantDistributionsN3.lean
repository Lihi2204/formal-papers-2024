module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyuki Ochiai, "A D-module approach to
   invariant distributions with finitely many orbits", arXiv:2402.17340 (v1),
   https://arxiv.org/abs/2402.17340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Algebra.Lie.RealForm
public import Papers.arxiv_2402_17340.LieDModuleN3
public import Papers.arxiv_2402_17340.WirtingerDModule
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Distribution.TensorProduct
public import TauCeti.Analysis.Distribution.LinearEquiv
import TauCeti.Analysis.Distribution.TestFunction.Integral
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Relatively Invariant Distributions, Real Form $\mathfrak{h}_{3\mathbb{R}}$, and $T_0^l$ ($n = 3$)

Formalization of the solution-space diagram and distribution-theoretic results in Section 3.1 of
Hiroyuki Ochiai, *A D-module approach to invariant distributions with finitely many orbits*
(`arXiv:2402.17340v1`), under standard Lean axioms:

- Conjugation involution $J_6$ on $X = \mathbb{C}^6$, real form $X_\mathbb{R} = \{(z_1, z_2, z_3,
  \overline{z_1}, \overline{z_2}, \overline{z_3})\}$, real Lie algebra
  $\mathfrak{g}_\mathbb{R} \subset \mathfrak{gl}(6, \mathbb{C})$, and real form
  $\mathfrak{h}_{3\mathbb{R}} = \mathfrak{h}_3 \cap \mathfrak{g}_\mathbb{R}$ with its
  explicit $(a, b, c) \in \mathbb{C}^3$ parameterization (`main.tex` lines 784, 792–800).
- Abstract and distributional solution-space inclusion square (`main.tex` line 781) with
  $\bigoplus_{l \in \mathbb{N}}$ direct-sum independence under the repaired characters
  $\chi_l$ and $\chi = 0$.
- Wirtinger $\mathcal{D}$-module structure on $\mathcal{D}'(X_\mathbb{R})$ via
  `xReal6Equiv : XReal6 ≃L[ℝ] (Fin 3 → ℂ)`, the Dirac hyperplane distribution
  $\delta(z_3, \overline{z_3})$, and the injective map
  `byxN3ToDist : moduleBYXN3 →ₗ[WeylAlgebra ℂ (Fin 6)] 𝓓'(⊤, ℂ)`.
- Tauchi's family $T_0^l = (\overline{z_1} \partial_{\overline{z_2}} +
  z_2 \partial_{z_3})^l |z_2|^2 \delta(z_3, \overline{z_3})$ (`tauchiT0`), proof of nonvanishing
  and linear independence, Lemma (`main.tex` lines 786–789) that
  $T_0^l \in \mathrm{Sol}(\mathcal{I}_{1l})$, relative invariance under
  $\mathfrak{h}_{3\mathbb{R}}$ with the repaired character $\chi = 0$, and formal disproof of
  $\mathfrak{h}_{3\mathbb{R}}$-invariance under the printed character $\chi^{\mathrm{print}}$
  (`main.tex` lines 751, 774, 790–801) witnessed by $I_6 \in \mathfrak{h}_{3\mathbb{R}}$.

## Main declarations

- `Papers.arxiv_2402_17340.involutionJ6`, `Papers.arxiv_2402_17340.XReal6`,
  `Papers.arxiv_2402_17340.gReal6`, `Papers.arxiv_2402_17340.h3N3Real`,
  `Papers.arxiv_2402_17340.isLieRealForm_h3N3Real`,
  `Papers.arxiv_2402_17340.finrank_h3N3Real`, `Papers.arxiv_2402_17340.mem_h3N3Real_iff`.
- `Papers.arxiv_2402_17340.solH3N3`, `Papers.arxiv_2402_17340.solI3N3`,
  `Papers.arxiv_2402_17340.solH1N3`, `Papers.arxiv_2402_17340.solI1N3`,
  `Papers.arxiv_2402_17340.diagram_solutionSpaces_n3`,
  `Papers.arxiv_2402_17340.homQuotientEquivSolSpace_M1N3`.
- `Papers.arxiv_2402_17340.xReal6Equiv`, `Papers.arxiv_2402_17340.instModuleWeylN3Dist`,
  `Papers.arxiv_2402_17340.deltaZ3ConjDist`, `Papers.arxiv_2402_17340.byxN3ToDist`,
  `Papers.arxiv_2402_17340.injective_byxN3ToDist`.
- `Papers.arxiv_2402_17340.tauchiT0`, `Papers.arxiv_2402_17340.tauchiT0_eq_byxN3ToDist`,
  `Papers.arxiv_2402_17340.tauchiT0_ne_zero`,
  `Papers.arxiv_2402_17340.linearIndependent_tauchiT0`,
  `Papers.arxiv_2402_17340.dsupport_tauchiT0_subset`,
  `Papers.arxiv_2402_17340.tauchiT0_mem_solI1N3`,
  `Papers.arxiv_2402_17340.tauchiT0_relInvariant_h3N3Real`,
  `Papers.arxiv_2402_17340.not_tauchiT0_relInvariant_charChiN3Printed`,
  `Papers.arxiv_2402_17340.diagram_solutionSpaces_n3_dist`.

## Source correspondence

- `main.tex` (§3.1, lines 781–803; Lemma on lines 786–789 and
  $\mathfrak{h}_{3\mathbb{R}}$ characterization on lines 790–801).

## Formalization Notes

- `main.tex` (§3.1, lines 751, 758, 774, 780, 790–801):
  with the printed $\chi_l(E_{66}) = 0$, the restricted character $\chi^{\mathrm{print}}$ sends
  $I_6 \in \mathfrak{h}_{3\mathbb{R}}$ to $-1$, so $(\rho - \chi^{\mathrm{print}})(I_6) T_0^l =
  T_0^l \neq 0$ (`not_tauchiT0_relInvariant_charChiN3Printed`). Under the sharp repair
  $\chi_l(E_{66}) = 1$, $\chi = 0$ on $\mathfrak{h}_3$ and $T_0^l$ is relatively invariant under
  $\mathfrak{h}_{3\mathbb{R}}$ (`tauchiT0_relInvariant_h3N3Real`).
-/

public section

namespace Papers.arxiv_2402_17340

open LineDeriv MeasureTheory
open scoped Distributions DirectSum Topology Papers.arxiv_2402_17340

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Real forms $X_\mathbb{R}$, $\mathfrak{g}_\mathbb{R}$, and $\mathfrak{h}_{3\mathbb{R}}$ for
$n = 3$ -/

section RealFormN3

/-- Conjugation involution matrix $J_6 = \begin{pmatrix} 0 & I_3 \\ I_3 & 0 \end{pmatrix}$ on
$\mathbb{C}^6$. -/
def involutionJ6 : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j : Fin 6 ↦ if (i.val + 3) % 6 = j.val then (1 : ℂ) else 0

@[simp, grind =]
theorem involutionJ6_apply (i j : Fin 6) :
    involutionJ6 i j = if (i.val + 3) % 6 = j.val then (1 : ℂ) else 0 := by rfl

/-- `involutionJ6` satisfies $J_6 \overline{J_6} = I_6$. -/
theorem involutionJ6_mul_map_star : involutionJ6 * involutionJ6.map star = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six]

/-- Real form $X_\mathbb{R} = \{(z_1, z_2, z_3, \overline{z_1}, \overline{z_2}, \overline{z_3})
\mid (z_1, z_2, z_3) \in \mathbb{C}^3\}$ of $\mathbb{C}^6$. -/
noncomputable def XReal6 : Submodule ℝ (Fin 6 → ℂ) :=
  Submodule.matrixVecRealForm involutionJ6

/-- Unfolding of `XReal6`. -/
theorem XReal6_def : XReal6 = Submodule.matrixVecRealForm involutionJ6 := by rfl

/-- Coordinate characterization $z \in X_\mathbb{R} \iff z_4 = \overline{z_1} \land z_5 =
\overline{z_2} \land z_6 = \overline{z_3}$. -/
theorem mem_XReal6_iff (z : Fin 6 → ℂ) :
    z ∈ XReal6 ↔ z 3 = star (z 0) ∧ z 4 = star (z 1) ∧ z 5 = star (z 2) := by
  rw [XReal6_def, Submodule.mem_matrixVecRealForm]
  constructor
  · intro hz
    have h3 := congrFun hz 3
    have h4 := congrFun hz 4
    have h5 := congrFun hz 5
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, involutionJ6_apply, Pi.star_apply]
      at h3 h4 h5
    norm_num at h3 h4 h5
    exact ⟨h3.symm, h4.symm, h5.symm⟩
  · rintro ⟨h3, h4, h5⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, h3, h4, h5]

/-- `XReal6` is a real form of $\mathbb{C}^6$. -/
theorem isRealForm_XReal6 : XReal6.IsRealForm :=
  Submodule.isRealForm_matrixVecRealForm involutionJ6_mul_map_star

/-- $\dim_\mathbb{R} X_\mathbb{R} = 6$ for $n = 3$. -/
theorem finrank_XReal6 : Module.finrank ℝ XReal6 = 6 :=
  Submodule.finrank_matrixVecRealForm involutionJ6_mul_map_star

/-- Real Lie algebra $\mathfrak{g}_\mathbb{R} = \{A \in \mathfrak{gl}(6, \mathbb{C}) \mid
J_6 \overline{A} J_6 = A\}$. -/
noncomputable def gReal6 : LieSubalgebra ℝ (Matrix (Fin 6) (Fin 6) ℂ) :=
  LieSubalgebra.matrixLieRealForm involutionJ6 involutionJ6_mul_map_star

/-- `gReal6` is a Lie real form of $\mathfrak{gl}(6, \mathbb{C})$. -/
theorem isLieRealForm_gReal6 : gReal6.IsLieRealForm :=
  LieSubalgebra.isLieRealForm_matrixLieRealForm involutionJ6_mul_map_star

/-- Real intersection $\mathfrak{h}_{3\mathbb{R}} = \mathfrak{h}_3 \cap \mathfrak{g}_\mathbb{R}$
for $n = 3$. -/
noncomputable def h3N3Real : LieSubalgebra ℝ (Matrix (Fin 6) (Fin 6) ℂ) :=
  h3N3.restrictScalars ℝ ⊓ gReal6

@[simp, grind =]
theorem mem_h3N3Real_iff_inf (A : Matrix (Fin 6) (Fin 6) ℂ) :
    A ∈ h3N3Real ↔ A ∈ h3N3 ∧ A ∈ gReal6 := by rfl

private lemma matrixLieConjInvolution_J6_mem_h3N3 {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A ∈ h3N3) :
    LinearMap.matrixLieConjInvolution involutionJ6 A ∈ h3N3 := by
  have h0 : A = A 0 0 • (E6 0 0 + E6 1 1 + E6 2 2) + A 3 3 • (E6 3 3 + E6 4 4 + E6 5 5) +
      A 3 1 • (E6 3 1 + E6 4 2) + A 0 4 • (E6 0 4 + E6 1 5) +
      A 0 2 • E6 0 2 + A 3 5 • E6 3 5 := by
    rcases (mem_h3N3_iff A).mp hA with
      ⟨hA1, h01, h12, h34, h45, h04, h01z, h03z, h05z, h25z, h45z⟩
    rcases (mem_h1N3_iff A).mp hA1 with
      ⟨ha0, ha5, _, ha31, ha12, ha13, ha14, ha21, ha23, ha24, ha32, ha34, ha41, ha43⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E6_apply, ha0 1 (by decide), ha0 2 (by decide), ha0 3 (by decide),
        ha0 4 (by decide), ha0 5 (by decide), ha5 1 (by decide), ha5 2 (by decide),
        ha5 3 (by decide), ha5 4 (by decide), h01, h12, h34, h45, h04, h01z, h03z, h05z, h25z,
        h45z, ha31, ha12, ha13, ha14, ha21, ha23, ha24, ha32, ha34, ha41, ha43]
  have hinv_sum : ∀ a1 a2 a3 a4 a5 a6 : ℂ,
      LinearMap.matrixLieConjInvolution involutionJ6
        (a1 • (E6 0 0 + E6 1 1 + E6 2 2) + a2 • (E6 3 3 + E6 4 4 + E6 5 5) +
          a3 • (E6 3 1 + E6 4 2) + a4 • (E6 0 4 + E6 1 5) +
          a5 • E6 0 2 + a6 • E6 3 5) =
      star a2 • (E6 0 0 + E6 1 1 + E6 2 2) + star a1 • (E6 3 3 + E6 4 4 + E6 5 5) +
        star a4 • (E6 3 1 + E6 4 2) + star a3 • (E6 0 4 + E6 1 5) +
        star a6 • E6 0 2 + star a5 • E6 3 5 := by
    intro a1 a2 a3 a4 a5 a6
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.matrixLieConjInvolution_apply, Matrix.mul_apply, Fin.sum_univ_six, E6_apply]
  rw [h0, hinv_sum]
  change _ ∈ (h3N3 : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ))
  rw [h3N3_toSubmodule_eq_span]; repeat' apply Submodule.add_mem
  all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- $\mathfrak{h}_{3\mathbb{R}}$ is a Lie real form of $\mathfrak{h}_3$ ($n = 3$). -/
theorem isLieRealForm_h3N3Real : h3N3Real.IsLieRealFormOf h3N3 :=
  LieSubalgebra.isLieRealFormOf_inf_matrixLieRealForm involutionJ6_mul_map_star
    fun _ hA ↦ matrixLieConjInvolution_J6_mem_h3N3 hA

/-- $\dim_\mathbb{R} \mathfrak{h}_{3\mathbb{R}} = 6$ for $n = 3$. -/
theorem finrank_h3N3Real : Module.finrank ℝ h3N3Real = 6 := by
  have h := LieSubalgebra.finrank_inf_matrixLieRealForm_eq involutionJ6_mul_map_star (H := h3N3)
    fun _ hA ↦ matrixLieConjInvolution_J6_mem_h3N3 hA
  change Module.finrank ℝ ↥(h3N3.restrictScalars ℝ ⊓ gReal6) = 6
  rw [gReal6, h, finrank_h3N3]

/-- Explicit $(a, b, c) \in \mathbb{C}^3$ parameterization of $\mathfrak{h}_{3\mathbb{R}}$
(`main.tex` lines 794–799). -/
theorem mem_h3N3Real_iff (A : Matrix (Fin 6) (Fin 6) ℂ) :
    A ∈ h3N3Real ↔ ∃ a b c : ℂ,
      A = a • (E6 0 0 + E6 1 1 + E6 2 2) + star a • (E6 3 3 + E6 4 4 + E6 5 5) +
        b • (E6 3 1 + E6 4 2) + star b • (E6 0 4 + E6 1 5) +
        c • E6 0 2 + star c • E6 3 5 := by
  constructor
  · rintro ⟨hA3, hAg⟩
    change A ∈ gReal6 at hAg
    rw [gReal6, LieSubalgebra.mem_matrixLieRealForm] at hAg
    have hA_eq : A = A 0 0 • (E6 0 0 + E6 1 1 + E6 2 2) +
        A 3 3 • (E6 3 3 + E6 4 4 + E6 5 5) + A 3 1 • (E6 3 1 + E6 4 2) +
        A 0 4 • (E6 0 4 + E6 1 5) + A 0 2 • E6 0 2 + A 3 5 • E6 3 5 := by
      rcases (mem_h3N3_iff A).mp hA3 with
        ⟨hA1, h01, h12, h34, h45, h04, h01z, h03z, h05z, h25z, h45z⟩
      rcases (mem_h1N3_iff A).mp hA1 with
        ⟨ha0, ha5, _, ha31, ha12, ha13, ha14, ha21, ha23, ha24, ha32, ha34, ha41, ha43⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E6_apply, ha0 1 (by decide), ha0 2 (by decide), ha0 3 (by decide),
          ha0 4 (by decide), ha0 5 (by decide), ha5 1 (by decide), ha5 2 (by decide),
          ha5 3 (by decide), ha5 4 (by decide), h01, h12, h34, h45, h04, h01z, h03z, h05z, h25z,
          h45z, ha31, ha12, ha13, ha14, ha21, ha23, ha24, ha32, ha34, ha41, ha43]
    have e33 : A 3 3 = star (A 0 0) := by
      have h := congrFun (congrFun hAg 3) 3
      simpa [Matrix.mul_apply, Fin.sum_univ_six] using h.symm
    have e04 : A 0 4 = star (A 3 1) := by
      have h := congrFun (congrFun hAg 0) 4
      simpa [Matrix.mul_apply, Fin.sum_univ_six] using h.symm
    have e35 : A 3 5 = star (A 0 2) := by
      have h := congrFun (congrFun hAg 3) 5
      simpa [Matrix.mul_apply, Fin.sum_univ_six] using h.symm
    refine ⟨A 0 0, A 3 1, A 0 2, ?_⟩
    rw [← e33, ← e04, ← e35]; exact hA_eq
  · rintro ⟨a, b, c, rfl⟩
    refine ⟨?_, ?_⟩
    · change _ ∈ (h3N3 : Submodule ℂ (Matrix (Fin 6) (Fin 6) ℂ))
      rw [h3N3_toSubmodule_eq_span]; repeat' apply Submodule.add_mem
      all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · change _ ∈ gReal6
      rw [gReal6, LieSubalgebra.mem_matrixLieRealForm]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_six, E6_apply]

/-- The $6 \times 6$ identity matrix belongs to $\mathfrak{h}_{3\mathbb{R}}$. -/
theorem one_mem_h3N3Real : (1 : Matrix (Fin 6) (Fin 6) ℂ) ∈ h3N3Real := by
  rw [mem_h3N3Real_iff]
  refine ⟨1, 0, 0, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [E6_apply]

end RealFormN3

/-! ### Abstract solution-space diagram theorem for $n = 3$ (`main.tex` L781) -/

section AbstractDiagramN3

variable (F : Type*) [AddCommGroup F] [Module (WeylAlgebra ℂ (Fin 6)) F] [Module ℂ F]
  [IsScalarTower ℂ (WeylAlgebra ℂ (Fin 6)) F]

/-- Solutions in `F` to the $(\rho - \chi)(\mathfrak{h}_3)$ system for $n = 3$. -/
noncomputable def solH3N3 : Submodule ℂ F :=
  solSpace 6 (Set.range (rhoSubChi 6 charChiN3)) F

/-- Solutions in `F` to the $\mathcal{I}_3$ system for $n = 3$. -/
noncomputable def solI3N3 : Submodule ℂ F :=
  solSpace 6 (idealI3N3 : Set (WeylAlgebra ℂ (Fin 6))) F

/-- Solutions in `F` to the $(\rho - \chi_l)(\mathfrak{h}_1)$ system for $n = 3$. -/
noncomputable def solH1N3 (l : ℕ) : Submodule ℂ F :=
  solSpace 6 (Set.range (rhoSubChi 6 (charChiLN3 l))) F

/-- Solutions in `F` to the $\mathcal{I}_{1l}$ system for $n = 3$. -/
noncomputable def solI1N3 (l : ℕ) : Submodule ℂ F :=
  solSpace 6 (idealI1N3 l : Set (WeylAlgebra ℂ (Fin 6))) F

@[simp]
theorem mem_solH3N3_iff (u : F) :
    u ∈ solH3N3 F ↔ ∀ P ∈ Set.range (rhoSubChi 6 charChiN3), P • u = 0 := by
  rw [solH3N3, mem_solSpace_iff]

@[simp]
theorem mem_solI3N3_iff (u : F) :
    u ∈ solI3N3 F ↔ ∀ P ∈ idealI3N3, P • u = 0 := by
  rw [solI3N3, mem_solSpace_iff]; rfl

@[simp]
theorem mem_solH1N3_iff (l : ℕ) (u : F) :
    u ∈ solH1N3 F l ↔ ∀ P ∈ Set.range (rhoSubChi 6 (charChiLN3 l)), P • u = 0 := by
  rw [solH1N3, mem_solSpace_iff]

@[simp]
theorem mem_solI1N3_iff (l : ℕ) (u : F) :
    u ∈ solI1N3 F l ↔ ∀ P ∈ idealI1N3 l, P • u = 0 := by
  rw [solI1N3, mem_solSpace_iff]; rfl

/-- Top horizontal inclusion $\mathrm{Sol}(\mathcal{I}_3) \le
\mathrm{Sol}((\rho - \chi)(\mathfrak{h}_3))$ for $n = 3$. -/
theorem solI3N3_le_solH3N3 : solI3N3 F ≤ solH3N3 F :=
  solSpace_antitone 6 F range_rhoSubChi_charChiN3_subset_idealI3N3

/-- Bottom summand inclusion $\mathrm{Sol}(\mathcal{I}_{1l}) \le
\mathrm{Sol}((\rho - \chi_l)(\mathfrak{h}_1))$ for $n = 3$. -/
theorem solI1N3_le_solH1N3 (l : ℕ) : solI1N3 F l ≤ solH1N3 F l :=
  solSpace_antitone 6 F (range_rhoSubChi_charChiLN3_subset_idealI1N3 l)

/-- Direct-sum independence of $\{\mathrm{Sol}((\rho - \chi_l)(\mathfrak{h}_1))\}_{l \in
\mathbb{N}}$ for $n = 3$ via $-(z_2 \partial_2 + z_4 \partial_4 - 1)$. -/
theorem iSupIndep_solH1N3 : iSupIndep (solH1N3 F) := by
  refine iSupIndep_solSpace_of_eigen (fun l ↦ Set.range (rhoSubChi 6 (charChiLN3 l)))
    (-(WeylAlgebra.X ℂ (1 : Fin 6) * WeylAlgebra.D ℂ 1 +
      WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 3 - 1))
    (fun l ↦ -(l : ℂ)) (fun _ _ h ↦ Nat.cast_injective (neg_inj.mp h)) fun l ↦ ?_
  refine ⟨⟨E6 1 1 + E6 3 3, E6_11_add_33_mem_h1N3⟩, ?_⟩
  simp only [rhoSubChi_def, map_add, vecFieldLieHom_E6, (charChiLN3_generators l).2.2.2.2.1,
    Algebra.algebraMap_eq_smul_one]
  module

/-- Injectivity of `DirectSum.coeLinearMap` on
$\bigoplus_{l \in \mathbb{N}} \mathrm{Sol}((\rho - \chi_l)(\mathfrak{h}_1))$ for $n = 3$. -/
theorem injective_coeLinearMap_solH1N3 :
    Function.Injective (DirectSum.coeLinearMap (solH1N3 F)) :=
  (iSupIndep_solH1N3 F).dfinsupp_lsum_injective

/-- Direct-sum independence of $\{\mathrm{Sol}(\mathcal{I}_{1l})\}_{l \in \mathbb{N}}$ for
$n = 3$ via $z_2 \partial_2 + z_4 \partial_4 - 1$. -/
theorem iSupIndep_solI1N3 : iSupIndep (solI1N3 F) := by
  refine iSupIndep_solSpace_of_eigen (fun l ↦ (idealI1N3 l : Set (WeylAlgebra ℂ (Fin 6))))
    (WeylAlgebra.X ℂ (1 : Fin 6) * WeylAlgebra.D ℂ 1 +
      WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 3 - 1)
    (fun l ↦ (l : ℂ)) Nat.cast_injective fun l ↦ ?_
  have hmem : WeylAlgebra.X ℂ (1 : Fin 6) * WeylAlgebra.D ℂ 1 +
      WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 3 - ((1 + l : ℕ) : ℂ) • 1 ∈ idealI1N3 l := by
    rw [idealI1N3_def]; exact Submodule.subset_span (by simp)
  refine SetLike.mem_coe.mpr ?_
  convert hmem using 1
  rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel

/-- Injectivity of `DirectSum.coeLinearMap` on
$\bigoplus_{l \in \mathbb{N}} \mathrm{Sol}(\mathcal{I}_{1l})$ for $n = 3$. -/
theorem injective_coeLinearMap_solI1N3 :
    Function.Injective (DirectSum.coeLinearMap (solI1N3 F)) :=
  (iSupIndep_solI1N3 F).dfinsupp_lsum_injective

/-- Solution-space diagram theorem for $n = 3$ (`main.tex` line 781). -/
theorem diagram_solutionSpaces_n3 :
    (solI3N3 F ≤ solH3N3 F) ∧
      (⨆ l : ℕ, solH1N3 F l ≤ solH3N3 F) ∧
      (⨆ l : ℕ, solI1N3 F l ≤ solI3N3 F) ∧
      (⨆ l : ℕ, solI1N3 F l ≤ ⨆ l : ℕ, solH1N3 F l) ∧
      iSupIndep (solH1N3 F) ∧
      iSupIndep (solI1N3 F) ∧
      Function.Injective (DirectSum.coeLinearMap (solH1N3 F)) ∧
      Function.Injective (DirectSum.coeLinearMap (solI1N3 F)) :=
  ⟨solI3N3_le_solH3N3 F,
   iSup_le fun l ↦ solSpace_antitone 6 F (range_rhoSubChi_charChiN3_subset_range_charChiLN3 l),
   iSup_le fun l ↦ solSpace_antitone 6 F (coe_idealI3N3_subset_idealI1N3 l),
   iSup_mono fun l ↦ solI1N3_le_solH1N3 F l,
   iSupIndep_solH1N3 F,
   iSupIndep_solI1N3 F,
   injective_coeLinearMap_solH1N3 F,
   injective_coeLinearMap_solI1N3 F⟩

/-- Identification $\mathrm{Hom}_{\mathcal{D}}(\mathcal{M}_{1l}, F) \simeq_{\mathbb{C}}
\mathrm{Sol}(\mathcal{I}_{1l}, F)$ for $n = 3$. -/
noncomputable def homQuotientEquivSolSpace_M1N3 (l : ℕ) :
    (moduleM1N3 l →ₗ[WeylAlgebra ℂ (Fin 6)] F) ≃ₗ[ℂ] solI1N3 F l :=
  homQuotientEquivSolSpace 6 (idealI1N3 l) F

end AbstractDiagramN3

/-! ### Wirtinger $\mathcal{D}$-module structure on $\mathcal{D}'(X_\mathbb{R})$ for $n = 3$ -/

section WirtingerN3Dist

/-- Continuous $\mathbb{R}$-linear coordinate isomorphism $X_\mathbb{R} \xrightarrow{\sim}
\mathbb{C}^3$ sending $(z_1, z_2, z_3, \overline{z_1}, \overline{z_2}, \overline{z_3}) \mapsto
(z_1, z_2, z_3)$. -/
noncomputable def xReal6Equiv : XReal6 ≃L[ℝ] (Fin 3 → ℂ) where
  toFun z := ![z.1 0, z.1 1, z.1 2]
  invFun w := ⟨![w 0, w 1, w 2, star (w 0), star (w 1), star (w 2)],
    (mem_XReal6_iff _).mpr ⟨rfl, rfl, rfl⟩⟩
  left_inv z := Subtype.ext (by
    obtain ⟨hz3, hz4, hz5⟩ := (mem_XReal6_iff z.1).mp z.2
    ext i; fin_cases i <;> simp [hz3, hz4, hz5])
  right_inv w := by ext i; fin_cases i <;> simp
  map_add' z₁ z₂ := by ext i; fin_cases i <;> simp
  map_smul' r z := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    have hc (k : Fin 6) : Continuous fun z : XReal6 ↦ z.1 k :=
      (continuous_apply k).comp continuous_subtype_val
    exact continuous_pi fun i ↦ by fin_cases i <;> [exact hc 0; exact hc 1; exact hc 2]
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2
    · exact continuous_star.comp (continuous_apply 0)
    · exact continuous_star.comp (continuous_apply 1)
    · exact continuous_star.comp (continuous_apply 2)) _

@[simp]
theorem xReal6Equiv_apply (z : XReal6) : xReal6Equiv z = ![z.1 0, z.1 1, z.1 2] := by rfl

@[simp]
theorem xReal6Equiv_symm_apply (w : Fin 3 → ℂ) :
    (xReal6Equiv.symm w : Fin 6 → ℂ) = ![w 0, w 1, w 2, star (w 0), star (w 1), star (w 2)] := by
  rfl

/-- Scoped left `WeylAlgebra ℂ (Fin 6)`-module action on `𝓓'((⊤ : Opens XReal6), ℂ)` via
`wirtingerAlgHom xReal6Equiv`. -/
noncomputable scoped instance instModuleWeylN3Dist :
    Module (WeylAlgebra ℂ (Fin 6)) 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) :=
  Module.compHom _ (wirtingerAlgHom xReal6Equiv).toRingHom

/-- Scoped `IsScalarTower ℂ (WeylAlgebra ℂ (Fin 6))` instance on
`𝓓'((⊤ : Opens XReal6), ℂ)`. -/
noncomputable scoped instance instIsScalarTowerWeylN3Dist :
    IsScalarTower ℂ (WeylAlgebra ℂ (Fin 6)) 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) :=
  instIsScalarTowerComplexWeylOfAlgHom (wirtingerAlgHom xReal6Equiv)

/-- Unfolding of the Weyl-algebra scalar action on `𝓓'((⊤ : Opens XReal6), ℂ)`. -/
theorem weylN3_smul_dist_eq (P : WeylAlgebra ℂ (Fin 6))
    (T : 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ)) :
    P • T = wirtingerAlgHom xReal6Equiv P T := by rfl

/-- The hyperplane Dirac distribution $\delta(z_3, \overline{z_3})$ on $X_\mathbb{R} \subset
\mathbb{C}^6$. -/
noncomputable def deltaZ3ConjDist : 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) :=
  wirtingerDelta xReal6Equiv

/-- Unfolding of `deltaZ3ConjDist`. -/
theorem deltaZ3ConjDist_def : deltaZ3ConjDist = wirtingerDelta xReal6Equiv := by rfl

/-- `deltaZ3ConjDist` is nonzero in $\mathcal{D}'(X_\mathbb{R})$. -/
theorem deltaZ3ConjDist_ne_zero : deltaZ3ConjDist ≠ 0 :=
  wirtingerDelta_ne_zero xReal6Equiv

private lemma idealJYXN3_le_ker_deltaZ3ConjDist :
    idealJYXN3 ≤ LinearMap.ker
      (LinearMap.toSpanSingleton (WeylAlgebra ℂ (Fin 6))
        𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) deltaZ3ConjDist) := by
  rw [idealJYXN3_def, Submodule.span_le]
  rintro _ (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, LinearMap.mem_ker,
    LinearMap.toSpanSingleton_apply]
  · simpa [weylN3_smul_dist_eq, deltaZ3ConjDist] using
      wirtinger_D_castSucc_smul_delta xReal6Equiv (0 : Fin 2)
  · simpa [weylN3_smul_dist_eq, deltaZ3ConjDist] using
      wirtinger_D_castSucc_smul_delta xReal6Equiv (1 : Fin 2)
  · simpa [weylN3_smul_dist_eq, deltaZ3ConjDist] using wirtinger_X_last_smul_delta xReal6Equiv
  · simpa [weylN3_smul_dist_eq, deltaZ3ConjDist] using
      wirtinger_D_conj_castSucc_smul_delta xReal6Equiv (0 : Fin 2)
  · simpa [weylN3_smul_dist_eq, deltaZ3ConjDist] using
      wirtinger_D_conj_castSucc_smul_delta xReal6Equiv (1 : Fin 2)
  · simpa [weylN3_smul_dist_eq, deltaZ3ConjDist] using wirtinger_X_conj_last_smul_delta xReal6Equiv

/-- Canonical `WeylAlgebra ℂ (Fin 6)`-linear map $\mathcal{B}_{Y|X} \to
\mathcal{D}'(X_\mathbb{R})$ sending $\delta(z_3, z_6) \mapsto \delta(z_3, \overline{z_3})$. -/
noncomputable def byxN3ToDist :
    moduleBYXN3 →ₗ[WeylAlgebra ℂ (Fin 6)] 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) :=
  Submodule.liftQ idealJYXN3
    (LinearMap.toSpanSingleton (WeylAlgebra ℂ (Fin 6)) _ deltaZ3ConjDist)
    idealJYXN3_le_ker_deltaZ3ConjDist

@[simp]
theorem byxN3ToDist_delta36 : byxN3ToDist delta36 = deltaZ3ConjDist := by
  rw [delta36_def, byxN3ToDist, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

@[simp]
theorem byxN3ToDist_mk (P : WeylAlgebra ℂ (Fin 6)) :
    byxN3ToDist (Submodule.Quotient.mk P) = P • deltaZ3ConjDist := by
  rw [byxN3ToDist, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]

/-- `byxN3ToDist` is injective by simplicity of $\mathcal{B}_{Y|X}$ and
$\delta(z_3, \overline{z_3}) \neq 0$. -/
theorem injective_byxN3ToDist : Function.Injective byxN3ToDist := by
  rw [← LinearMap.ker_eq_bot]
  refine (eq_bot_or_eq_top (LinearMap.ker byxN3ToDist)).resolve_right fun htop ↦ ?_
  have hmem : delta36 ∈ LinearMap.ker byxN3ToDist := htop ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, byxN3ToDist_delta36] at hmem
  exact deltaZ3ConjDist_ne_zero hmem

end WirtingerN3Dist

/-! ### Tauchi's distribution $T_0^l$ and invariance / nonvanishing theorem -/

section TauchiN3

/-- Tauchi's distribution $T_0^l = (\overline{z_1} \partial_{\overline{z_2}} +
z_2 \partial_{z_3})^l |z_2|^2 \delta(z_3, \overline{z_3})$ on $X_\mathbb{R} \subset \mathbb{C}^6$
(`main.tex` line 788). -/
noncomputable def tauchiT0 (l : ℕ) : 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) :=
  ((WeylAlgebra.X ℂ (3 : Fin 6) * WeylAlgebra.D ℂ 4 +
      WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 2) ^ l) •
    Distribution.smulLeftCLM
      ((((wirtingerReCoord xReal6Equiv 1).contDiff :
          ContDiff ℝ (⊤ : ℕ∞) (wirtingerReCoord xReal6Equiv 1)).pow 2).add
        (((wirtingerImCoord xReal6Equiv 1).contDiff :
          ContDiff ℝ (⊤ : ℕ∞) (wirtingerImCoord xReal6Equiv 1)).pow 2))
      deltaZ3ConjDist

/-- Definitional unfolding of `tauchiT0`. -/
theorem tauchiT0_def (l : ℕ) :
    tauchiT0 l =
      ((WeylAlgebra.X ℂ (3 : Fin 6) * WeylAlgebra.D ℂ 4 +
          WeylAlgebra.X ℂ 1 * WeylAlgebra.D ℂ 2) ^ l) •
        Distribution.smulLeftCLM
          ((((wirtingerReCoord xReal6Equiv 1).contDiff :
              ContDiff ℝ (⊤ : ℕ∞) (wirtingerReCoord xReal6Equiv 1)).pow 2).add
            (((wirtingerImCoord xReal6Equiv 1).contDiff :
              ContDiff ℝ (⊤ : ℕ∞) (wirtingerImCoord xReal6Equiv 1)).pow 2))
          deltaZ3ConjDist := by
  rfl

/-- Identification $T_0^l = \mathrm{byxN3ToDist}(T_l)$ with the section $T_l \in
\mathcal{B}_{Y|X}$ (`main.tex` lines 638, 788). -/
theorem tauchiT0_eq_byxN3ToDist (l : ℕ) : tauchiT0 l = byxN3ToDist (sectionTlN3 l) := by
  have hmul :
      Distribution.smulLeftCLM
          ((((wirtingerReCoord xReal6Equiv 1).contDiff :
              ContDiff ℝ (⊤ : ℕ∞) (wirtingerReCoord xReal6Equiv 1)).pow 2).add
            (((wirtingerImCoord xReal6Equiv 1).contDiff :
              ContDiff ℝ (⊤ : ℕ∞) (wirtingerImCoord xReal6Equiv 1)).pow 2))
          deltaZ3ConjDist =
        (WeylAlgebra.X ℂ (1 : Fin 6) * WeylAlgebra.X ℂ 4) • deltaZ3ConjDist := by
    rw [weylN3_smul_dist_eq]
    exact (wirtinger_mul_conj_smulLeftCLM xReal6Equiv 1 deltaZ3ConjDist).symm
  rw [tauchiT0_def, hmul, ← mul_smul, add_comm (WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 4),
    sectionTlN3_def, ← byxN3ToDist_delta36, ← map_smul]

/-- Lemma (`main.tex` lines 786–789): $T_0^l$ belongs to $\mathrm{Sol}(\mathcal{I}_{1l}) \simeq
\mathrm{Hom}_{\mathcal{D}}(\mathcal{M}_{1l}, \mathcal{D}'(X_\mathbb{R}))$. -/
theorem tauchiT0_mem_solI1N3 (l : ℕ) :
    tauchiT0 l ∈ solI1N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) l := by
  rw [mem_solI1N3_iff]
  intro P hP
  have hP' : P • sectionTlN3 l = 0 := by
    change P ∈ {Q : WeylAlgebra ℂ (Fin 6) | Q • sectionTlN3 l = 0}
    rw [annihilator_sectionTlN3 l]
    exact hP
  rw [tauchiT0_eq_byxN3ToDist, ← map_smul, hP', map_zero]

/-- $T_0^l$ is relatively invariant under $\mathfrak{h}_1$ with the repaired character
$\chi_l$. -/
theorem tauchiT0_mem_solH1N3 (l : ℕ) :
    tauchiT0 l ∈ solH1N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) l :=
  solI1N3_le_solH1N3 _ l (tauchiT0_mem_solI1N3 l)

/-- $T_0^l$ is annihilated by the repaired ideal $\mathcal{I}_3$. -/
theorem tauchiT0_mem_solI3N3 (l : ℕ) :
    tauchiT0 l ∈ solI3N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) := by
  rw [mem_solI3N3_iff]
  intro P hP
  exact (mem_solI1N3_iff _ _ _).mp (tauchiT0_mem_solI1N3 l) P
    (coe_idealI3N3_subset_idealI1N3 l hP)

/-- $T_0^l$ is invariant under $\mathfrak{h}_3$ with the repaired character $\chi = 0$. -/
theorem tauchiT0_mem_solH3N3 (l : ℕ) :
    tauchiT0 l ∈ solH3N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) :=
  solI3N3_le_solH3N3 _ (tauchiT0_mem_solI3N3 l)

/-- $T_0^l$ is invariant under the real subalgebra $\mathfrak{h}_{3\mathbb{R}}$ with the
repaired character $\chi = 0$ (`main.tex` lines 790–801). -/
theorem tauchiT0_relInvariant_h3N3Real (l : ℕ) {A : Matrix (Fin 6) (Fin 6) ℂ}
    (hA : A ∈ h3N3Real) :
    rhoSubChi 6 charChiN3 ⟨A, ((mem_h3N3Real_iff_inf A).mp hA).1⟩ • tauchiT0 l = 0 :=
  (mem_solH3N3_iff _ _).mp (tauchiT0_mem_solH3N3 l) _
    ⟨⟨A, ((mem_h3N3Real_iff_inf A).mp hA).1⟩, rfl⟩

/-- Support of $T_0^l$ lies in the hyperplane $\{z \in X_\mathbb{R} \mid z_3 = 0\}$. -/
theorem dsupport_tauchiT0_subset (l : ℕ) :
    Distribution.dsupport (tauchiT0 l) ⊆ {z : XReal6 | z.1 2 = 0} := by
  rw [tauchiT0_eq_byxN3ToDist, sectionTlN3_def, map_smul, byxN3ToDist_delta36,
    weylN3_smul_dist_eq]
  refine (dsupport_wirtingerAlgHom_subset xReal6Equiv _ deltaZ3ConjDist).trans ?_
  refine (dsupport_wirtingerDelta_subset xReal6Equiv).trans fun z hz ↦ ?_
  simpa [xReal6Equiv_apply] using hz

/-! ### Nonvanishing, linear independence of $T_0^l$, and disproof of printed $\chi$-invariance -/

private lemma testFun6_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : TopologicalSpace.Opens E}
    (f g : 𝓓(Ω, F)) (x : E) : (f + g) x = f x + g x := rfl

private lemma testFun6_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : TopologicalSpace.Opens E}
    (f g : 𝓓(Ω, F)) (x : E) : (f - g) x = f x - g x := rfl

private lemma testFun6_smul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} (c : ℂ) (f : 𝓓(Ω, ℂ)) (x : E) :
    (c • f) x = c * f x := rfl

private lemma complexPairing6_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : TopologicalSpace.Opens E} (T S : 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (T - S).complexPairing φ = T.complexPairing φ - S.complexPairing φ := by
  rw [sub_eq_add_neg, Distribution.complexPairing_add, ← neg_one_smul ℂ S,
    Distribution.complexPairing_smul]
  ring

private noncomputable def prodTestComplex6
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ))
    (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    𝓓((⊤ : TopologicalSpace.Opens (Fin 3 → ℂ)), ℂ) :=
  (splitLastCLE 2).symm.transportTestFunction (Set.mapsTo_univ (splitLastCLE 2).symm _)
    (TestFunction.prodSMulCLM (V := (⊤ : TopologicalSpace.Opens ((Fin 2 → ℂ) × ℂ)))
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ₂) Set.univ_prod_univ.le ψ₁ +
      Complex.I • TestFunction.prodSMulCLM (V := (⊤ : TopologicalSpace.Opens ((Fin 2 → ℂ) × ℂ)))
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ₂) Set.univ_prod_univ.le ψ₁)

private lemma prodTestComplex6_apply
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ))
    (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) (w : Fin 3 → ℂ) :
    prodTestComplex6 ψ₁ ψ₂ w = ψ₁ (Fin.init w) * ψ₂ (w (Fin.last 2)) := by
  simp only [prodTestComplex6, ContinuousLinearEquiv.transportTestFunction_apply,
    ContinuousLinearEquiv.symm_symm, splitLastCLE_apply, testFun6_add_apply, testFun6_smul_apply,
    TestFunction.prodSMulCLM_apply, TestFunction.postcompCLM_apply, Function.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im (ψ₂ (w (Fin.last 2)))]
  ring

private lemma prodTestComplex6_ofReal
    (φ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℝ))
    (φ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ)) :
    prodTestComplex6 (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₁)
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂) =
      TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
        ((splitLastCLE 2).symm.transportTestFunction (Set.mapsTo_univ (splitLastCLE 2).symm _)
          (TestFunction.prodSMulCLM (V := (⊤ : TopologicalSpace.Opens ((Fin 2 → ℂ) × ℂ)))
            φ₂ Set.univ_prod_univ.le φ₁)) := by
  ext w
  rw [prodTestComplex6_apply]
  simp [splitLastCLE_apply, mul_comm]

private lemma complexPairing_wirtingerDeltaBase6_prodTest
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ))
    (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    (wirtingerDeltaBase 2).complexPairing (prodTestComplex6 ψ₁ ψ₂) =
      ((1 : ℂ) / (-2 * Complex.I)) * (∫ w₁ : Fin 2 → ℂ, ψ₁ w₁ ∂volume) * ψ₂ 0 := by
  let S : 𝓓'((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ) :=
    Distribution.ofFun ⊤ (fun _ ↦ (1 : ℂ)) volume ⊤
  let T : 𝓓'((⊤ : TopologicalSpace.Opens ℂ), ℂ) :=
    Distribution.mapCLM Complex.ofRealCLM (Distribution.delta (0 : ℂ))
  have hbase : wirtingerDeltaBase 2 = ((1 : ℂ) / (-2 * Complex.I)) •
      transportDistEquiv (splitLastCLE 2) (S.tensorProduct T
        (V := (⊤ : TopologicalSpace.Opens ((Fin 2 → ℂ) × ℂ))) Set.univ_prod_univ.ge) := by
    rw [wirtingerDeltaBase_def, transportDistEquiv_def]
  rw [hbase, Distribution.complexPairing_smul, complexPairing_transportDistEquiv]
  have hχ : ∀ p : (Fin 2 → ℂ) × ℂ,
      ((splitLastCLE 2).transportTestFunction
        (Ω := (⊤ : TopologicalSpace.Opens ((Fin 2 → ℂ) × ℂ))) (Set.mapsTo_univ _ _)
        (prodTestComplex6 ψ₁ ψ₂)) p = ψ₁ p.1 * ψ₂ p.2 := by
    intro p
    rw [ContinuousLinearEquiv.transportTestFunction_apply, splitLastCLE_symm_apply,
      prodTestComplex6_apply]
    simp only [Fin.init_snoc, Fin.snoc_last]
  rw [Distribution.complexPairing_tensorProduct_eq_mul S T Set.univ_prod_univ.ge
    Set.univ_prod_univ.le hχ,
    Distribution.complexPairing_ofFun (locallyIntegrableOn_const (1 : ℂ)),
    Distribution.complexPairing_mapCLM_ofRealCLM_delta]
  simp [mul_assoc]

private noncomputable def mulCoordTest2 (j : Fin 2)
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ)) :
    𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ) :=
  TestFunction.smulLeftCLM
      (wirtingerReCoord (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℂ)) j).contDiff ψ₁ +
    Complex.I • TestFunction.smulLeftCLM
      (wirtingerImCoord (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℂ)) j).contDiff ψ₁

private lemma mulCoordTest2_apply (j : Fin 2)
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ)) (w₁ : Fin 2 → ℂ) :
    mulCoordTest2 j ψ₁ w₁ = w₁ j * ψ₁ w₁ := by
  simp only [mulCoordTest2, testFun6_add_apply, testFun6_smul_apply,
    TestFunction.smulLeftCLM_apply, wirtingerReCoord_apply, wirtingerImCoord_apply,
    ContinuousLinearEquiv.refl_apply, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im (w₁ j)]
  ring

private noncomputable def mulConjCoordTest2 (j : Fin 2)
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ)) :
    𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ) :=
  TestFunction.smulLeftCLM
      (wirtingerReCoord (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℂ)) j).contDiff ψ₁ -
    Complex.I • TestFunction.smulLeftCLM
      (wirtingerImCoord (ContinuousLinearEquiv.refl ℝ (Fin 2 → ℂ)) j).contDiff ψ₁

private lemma mulConjCoordTest2_apply (j : Fin 2)
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ)) (w₁ : Fin 2 → ℂ) :
    mulConjCoordTest2 j ψ₁ w₁ = star (w₁ j) * ψ₁ w₁ := by
  simp only [mulConjCoordTest2, testFun6_sub_apply, testFun6_smul_apply,
    TestFunction.smulLeftCLM_apply, wirtingerReCoord_apply, wirtingerImCoord_apply,
    ContinuousLinearEquiv.refl_apply, Complex.real_smul]
  have hst : star (w₁ j) = ((w₁ j).re : ℂ) - Complex.I * ((w₁ j).im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hst]; ring

private lemma complexPairing_wirtingerX_castSucc_prod6 (j : Fin 2)
    (U : 𝓓'((⊤ : TopologicalSpace.Opens (Fin 3 → ℂ)), ℂ))
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ))
    (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℂ))
        (WeylAlgebra.X ℂ (Fin.castAdd 3 j.castSucc)) U).complexPairing
        (prodTestComplex6 ψ₁ ψ₂) =
      U.complexPairing (prodTestComplex6 (mulCoordTest2 j ψ₁) ψ₂) := by
  rw [wirtingerAlgHom_X, wirtingerXOp_castAdd_apply, Distribution.complexPairing_add,
    Distribution.complexPairing_smul, Distribution.complexPairing_smulLeftCLM,
    Distribution.complexPairing_smulLeftCLM,
    show U.complexPairing (TestFunction.smulLeftCLM _ (prodTestComplex6 ψ₁ ψ₂)) +
        Complex.I * U.complexPairing (TestFunction.smulLeftCLM _ (prodTestComplex6 ψ₁ ψ₂)) =
        U.complexPairing (TestFunction.smulLeftCLM _ (prodTestComplex6 ψ₁ ψ₂) +
          Complex.I • TestFunction.smulLeftCLM _ (prodTestComplex6 ψ₁ ψ₂)) by
      rw [map_add, map_smul, smul_eq_mul]]
  congr 1; ext w
  simp only [testFun6_add_apply, testFun6_smul_apply, TestFunction.smulLeftCLM_apply,
    wirtingerReCoord_apply, wirtingerImCoord_apply, ContinuousLinearEquiv.refl_apply,
    prodTestComplex6_apply, mulCoordTest2_apply, Complex.real_smul, Fin.init_def]
  conv_rhs => rw [← Complex.re_add_im (w j.castSucc)]
  ring

private lemma complexPairing_wirtingerX_conj_castSucc_prod6 (j : Fin 2)
    (U : 𝓓'((⊤ : TopologicalSpace.Opens (Fin 3 → ℂ)), ℂ))
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ))
    (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℂ))
        (WeylAlgebra.X ℂ (Fin.natAdd 3 j.castSucc)) U).complexPairing
        (prodTestComplex6 ψ₁ ψ₂) =
      U.complexPairing (prodTestComplex6 (mulConjCoordTest2 j ψ₁) ψ₂) := by
  rw [wirtingerAlgHom_X, wirtingerXOp_natAdd_apply, complexPairing6_sub,
    Distribution.complexPairing_smul, Distribution.complexPairing_smulLeftCLM,
    Distribution.complexPairing_smulLeftCLM,
    show U.complexPairing (TestFunction.smulLeftCLM _ (prodTestComplex6 ψ₁ ψ₂)) -
        Complex.I * U.complexPairing (TestFunction.smulLeftCLM _ (prodTestComplex6 ψ₁ ψ₂)) =
        U.complexPairing (TestFunction.smulLeftCLM _ (prodTestComplex6 ψ₁ ψ₂) -
          Complex.I • TestFunction.smulLeftCLM _ (prodTestComplex6 ψ₁ ψ₂)) by
      rw [map_sub, map_smul, smul_eq_mul]]
  congr 1; ext w
  simp only [testFun6_sub_apply, testFun6_smul_apply, TestFunction.smulLeftCLM_apply,
    wirtingerReCoord_apply, wirtingerImCoord_apply, ContinuousLinearEquiv.refl_apply,
    prodTestComplex6_apply, mulConjCoordTest2_apply, Complex.real_smul, Fin.init_def]
  have hst : star (w j.castSucc) =
      ((w j.castSucc).re : ℂ) - Complex.I * ((w j.castSucc).im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hst]; ring

private noncomputable def wirtingerAdjDTest6 (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ) :=
  (-(2 : ℂ)⁻¹) • (∂_{(1 : ℂ)} ψ₂ - Complex.I • ∂_{Complex.I} ψ₂)

private lemma complexPairing_wirtingerD_last_prod6
    (U : 𝓓'((⊤ : TopologicalSpace.Opens (Fin 3 → ℂ)), ℂ))
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ))
    (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℂ))
        (WeylAlgebra.D ℂ (Fin.castAdd 3 (Fin.last 2))) U).complexPairing
        (prodTestComplex6 ψ₁ ψ₂) =
      U.complexPairing (prodTestComplex6 ψ₁ (wirtingerAdjDTest6 ψ₂)) := by
  let e0 := ContinuousLinearEquiv.refl ℝ (Fin 3 → ℂ)
  rw [wirtingerAlgHom_D, wirtingerDOp_castAdd_apply, Distribution.complexPairing_smul,
    complexPairing6_sub, Distribution.complexPairing_smul, Distribution.complexPairing_lineDerivOp,
    Distribution.complexPairing_lineDerivOp]
  rw [show (2 : ℂ)⁻¹ * (-U.complexPairing (∂_{wirtingerReVec e0 (Fin.last 2)}
        (prodTestComplex6 ψ₁ ψ₂)) -
      Complex.I * -U.complexPairing (∂_{wirtingerImVec e0 (Fin.last 2)}
        (prodTestComplex6 ψ₁ ψ₂))) =
      U.complexPairing ((-(2 : ℂ)⁻¹) •
        (∂_{wirtingerReVec e0 (Fin.last 2)} (prodTestComplex6 ψ₁ ψ₂) -
          Complex.I • ∂_{wirtingerImVec e0 (Fin.last 2)} (prodTestComplex6 ψ₁ ψ₂))) by
    rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul]; ring]
  congr 1; ext w
  let L₁ : (Fin 3 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℂ) ℂ).comp (splitLastCLE 2).toContinuousLinearMap
  let L₂ : (Fin 3 → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℂ) ℂ).comp (splitLastCLE 2).toContinuousLinearMap
  have hL₁_val (y : Fin 3 → ℂ) : L₁ y = Fin.init y := by simp [L₁, splitLastCLE_apply]
  have hL₂_val (y : Fin 3 → ℂ) : L₂ y = y (Fin.last 2) := by simp [L₂, splitLastCLE_apply]
  have hL₁_eq : (fun y ↦ ψ₁ (Fin.init y)) = (ψ₁ : (Fin 2 → ℂ) → ℂ) ∘ L₁ := by
    ext y; simp [hL₁_val]
  have hL₂_eq : (fun y ↦ ψ₂ (y (Fin.last 2))) = (ψ₂ : ℂ → ℂ) ∘ L₂ := by
    ext y; simp [hL₂_val]
  have hmul_eq : (prodTestComplex6 ψ₁ ψ₂ : (Fin 3 → ℂ) → ℂ) =
      (fun y ↦ ψ₁ (Fin.init y)) * (fun y ↦ ψ₂ (y (Fin.last 2))) := by
    ext y; exact prodTestComplex6_apply ψ₁ ψ₂ y
  have hderiv (v : Fin 3 → ℂ) (hv : Fin.init v = 0) :
      (∂_{v} (prodTestComplex6 ψ₁ ψ₂)) w = ψ₁ (Fin.init w) * (∂_{v (Fin.last 2)} ψ₂)
        (w (Fin.last 2)) := by
    have hd1 : DifferentiableAt ℝ (fun y ↦ ψ₁ (Fin.init y)) w := by
      rw [hL₁_eq]; exact ((ψ₁.contDiff.differentiable (by simp)) _).comp w L₁.differentiableAt
    have hd2 : DifferentiableAt ℝ (fun y ↦ ψ₂ (y (Fin.last 2))) w := by
      rw [hL₂_eq]; exact ((ψ₂.contDiff.differentiable (by simp)) _).comp w L₂.differentiableAt
    have hfd1 : fderiv ℝ (fun y ↦ ψ₁ (Fin.init y)) w v = 0 := by
      rw [hL₁_eq, fderiv_comp w ((ψ₁.contDiff.differentiable (by simp)) _) L₁.differentiableAt,
        ContinuousLinearMap.comp_apply, L₁.fderiv, hL₁_val, hL₁_val, hv, map_zero]
    have hfd2 : fderiv ℝ (fun y ↦ ψ₂ (y (Fin.last 2))) w v =
        fderiv ℝ (ψ₂ : ℂ → ℂ) (w (Fin.last 2)) (v (Fin.last 2)) := by
      rw [hL₂_eq, fderiv_comp w ((ψ₂.contDiff.differentiable (by simp)) _) L₂.differentiableAt,
        ContinuousLinearMap.comp_apply, L₂.fderiv, hL₂_val, hL₂_val]
    have hdP : DifferentiableAt ℝ (prodTestComplex6 ψ₁ ψ₂ : (Fin 3 → ℂ) → ℂ) w :=
      (prodTestComplex6 ψ₁ ψ₂).contDiff.differentiable (by simp) w
    have hfd : fderiv ℝ (prodTestComplex6 ψ₁ ψ₂ : (Fin 3 → ℂ) → ℂ) w v =
        ψ₁ (Fin.init w) * fderiv ℝ (ψ₂ : ℂ → ℂ) (w (Fin.last 2)) (v (Fin.last 2)) := by
      rw [hmul_eq, fderiv_mul hd1 hd2]
      simp only [add_apply, smul_apply, smul_eq_mul, hfd1, hfd2, zero_mul, add_zero, mul_comm]
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top,
      hdP.lineDeriv_eq_fderiv, hfd, TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
      TestFunction.lineDerivCLM_apply_of_le le_top,
      ((ψ₂.contDiff.differentiable (by simp)) _).lineDeriv_eq_fderiv]
  have hre_init : Fin.init (wirtingerReVec e0 (Fin.last 2)) = 0 := by
    ext i; fin_cases i <;> simp [wirtingerReVec_def, Fin.init, e0]
  have him_init : Fin.init (wirtingerImVec e0 (Fin.last 2)) = 0 := by
    ext i; fin_cases i <;> simp [wirtingerImVec_def, Fin.init, e0]
  have hre_last : wirtingerReVec e0 (Fin.last 2) (Fin.last 2) = 1 := by
    simp [wirtingerReVec_def, e0]
  have him_last : wirtingerImVec e0 (Fin.last 2) (Fin.last 2) = Complex.I := by
    simp [wirtingerImVec_def, e0]
  simp only [testFun6_smul_apply, testFun6_sub_apply, prodTestComplex6_apply,
    wirtingerAdjDTest6]
  rw [hderiv _ hre_init, hderiv _ him_init, hre_last, him_last]
  ring

private lemma mulCoordTest2_iter (j : Fin 2) (k : ℕ)
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ)) (w₁ : Fin 2 → ℂ) :
    ((mulCoordTest2 j)^[k] ψ₁) w₁ = w₁ j ^ k * ψ₁ w₁ := by
  induction k generalizing ψ₁ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', mulCoordTest2_apply, ih, pow_succ', mul_assoc]

private lemma complexPairing_wirtinger_X1pow_Xconj_D2pow_prod6 (k p : ℕ) (j : Fin 2)
    (U : 𝓓'((⊤ : TopologicalSpace.Opens (Fin 3 → ℂ)), ℂ))
    (ψ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ))
    (ψ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℂ))
        (WeylAlgebra.X ℂ (Fin.castAdd 3 (1 : Fin 2).castSucc) ^ k *
          WeylAlgebra.X ℂ (Fin.natAdd 3 j.castSucc) *
          WeylAlgebra.D ℂ (Fin.castAdd 3 (Fin.last 2)) ^ p) U).complexPairing
        (prodTestComplex6 ψ₁ ψ₂) =
      U.complexPairing
        (prodTestComplex6 (mulConjCoordTest2 j ((mulCoordTest2 1)^[k] ψ₁))
          (wirtingerAdjDTest6^[p] ψ₂)) := by
  have hX (k : ℕ) (V : 𝓓'((⊤ : TopologicalSpace.Opens (Fin 3 → ℂ)), ℂ))
      (η₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ)) :
      (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℂ))
          (WeylAlgebra.X ℂ (Fin.castAdd 3 (1 : Fin 2).castSucc) ^ k) V).complexPairing
          (prodTestComplex6 η₁ ψ₂) =
        V.complexPairing (prodTestComplex6 ((mulCoordTest2 1)^[k] η₁) ψ₂) := by
    induction k generalizing V η₁ with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp,
        complexPairing_wirtingerX_castSucc_prod6, ih, Function.iterate_succ_apply]
  have hD (p : ℕ) (V : 𝓓'((⊤ : TopologicalSpace.Opens (Fin 3 → ℂ)), ℂ))
      (η₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℂ))
      (η₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
      (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℂ))
          (WeylAlgebra.D ℂ (Fin.castAdd 3 (Fin.last 2)) ^ p) V).complexPairing
          (prodTestComplex6 η₁ η₂) =
        V.complexPairing (prodTestComplex6 η₁ (wirtingerAdjDTest6^[p] η₂)) := by
    induction p generalizing V η₂ with
    | zero => simp
    | succ p ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp,
        complexPairing_wirtingerD_last_prod6, ih, Function.iterate_succ_apply]
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hX,
    complexPairing_wirtingerX_conj_castSucc_prod6, hD]

private lemma wirtingerAdjDTest6_eventuallyEq_rePow_succ
    {ψ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)}
    {c : ℂ} {k : ℕ} (hψ : (ψ : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ c * (z.re : ℂ) ^ (k + 1)) :
    (wirtingerAdjDTest6 ψ : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ ((-(2 : ℂ)⁻¹) * (k + 1 : ℂ) * c) * (z.re : ℂ) ^ k := by
  let reC : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have hreC_fderiv (z : ℂ) : fderiv ℝ reC z = reC := reC.fderiv
  have hg_fderiv (z v : ℂ) :
      fderiv ℝ (fun w : ℂ ↦ c * (w.re : ℂ) ^ (k + 1)) z v =
        c * ((k + 1 : ℂ) * (z.re : ℂ) ^ k * reC v) := by
    have hsm :
        fderiv ℝ (fun w : ℂ ↦ c • (reC w ^ (k + 1))) z =
          c • fderiv ℝ (fun w : ℂ ↦ reC w ^ (k + 1)) z :=
      fderiv_const_smul (reC.differentiableAt.pow (k + 1)) c
    have hpow :
        fderiv ℝ (fun w : ℂ ↦ reC w ^ (k + 1)) z =
          ((k + 1) • reC z ^ k) • fderiv ℝ reC z :=
      fderiv_pow (k + 1) reC.differentiableAt
    change fderiv ℝ (fun w : ℂ ↦ c • (reC w ^ (k + 1))) z v = _
    rw [hsm, smul_apply, hpow, smul_apply, hreC_fderiv]
    simp only [reC, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  filter_upwards [hψ.eventually_nhds] with z hz
  have hd_ψ : DifferentiableAt ℝ (ψ : ℂ → ℂ) z := (ψ.contDiff.differentiable (by simp)) z
  have h1 : (∂_{(1 : ℂ)} ψ) z = c * ((k + 1 : ℂ) * (z.re : ℂ) ^ k) := by
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top,
      hd_ψ.lineDeriv_eq_fderiv, Filter.EventuallyEq.fderiv_eq hz, hg_fderiv]
    simp [reC]
  have hI : (∂_{Complex.I} ψ) z = 0 := by
    rw [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top,
      hd_ψ.lineDeriv_eq_fderiv, Filter.EventuallyEq.fderiv_eq hz, hg_fderiv]
    simp [reC]
  simp only [wirtingerAdjDTest6, testFun6_smul_apply, testFun6_sub_apply, h1, hI,
    mul_zero, sub_zero]
  ring

private lemma wirtingerAdjDTest6_iter_rePow_zero (n : ℕ)
    {ψ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)}
    (hψ : (ψ : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (z.re : ℂ) ^ n) :
    ∀ j ≤ n, (wirtingerAdjDTest6^[j] ψ : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ ((-(2 : ℂ)⁻¹) ^ j * (Nat.descFactorial n j : ℂ)) * (z.re : ℂ) ^ (n - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa [Nat.descFactorial_zero] using hψ
  | succ j ih =>
    intro hj
    have hjle : j ≤ n := Nat.le_of_succ_le hj
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hj
    have hsub : n - j = m + 1 := by omega
    have hih := ih hjle
    rw [hsub] at hih
    have hstep := wirtingerAdjDTest6_eventuallyEq_rePow_succ hih
    have hsub' : n - (j + 1) = m := by omega
    rw [Function.iterate_succ_apply', hsub']
    refine hstep.mono fun z hz ↦ ?_
    rw [hz, pow_succ', Nat.descFactorial_succ, hsub, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma tauchiT0_succ_op (m : ℕ) :
    WeylAlgebra.X ℂ (1 : Fin 6) ^ (m + 1) *
        (WeylAlgebra.X ℂ 1 * WeylAlgebra.X ℂ 4 * WeylAlgebra.D ℂ 2 ^ (m + 1) +
          ((m + 1 : ℕ) : ℂ) • (WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 2 ^ m)) =
      WeylAlgebra.X ℂ (Fin.castAdd 3 (1 : Fin 2).castSucc) ^ (m + 2) *
          WeylAlgebra.X ℂ (Fin.natAdd 3 (1 : Fin 2).castSucc) *
          WeylAlgebra.D ℂ (Fin.castAdd 3 (Fin.last 2)) ^ (m + 1) +
        ((m + 1 : ℕ) : ℂ) •
          (WeylAlgebra.X ℂ (Fin.castAdd 3 (1 : Fin 2).castSucc) ^ (m + 1) *
            WeylAlgebra.X ℂ (Fin.natAdd 3 (0 : Fin 2).castSucc) *
            WeylAlgebra.D ℂ (Fin.castAdd 3 (Fin.last 2)) ^ m) := by
  have h1 : (WeylAlgebra.X ℂ (1 : Fin 6) : WeylAlgebra ℂ (Fin 6)) =
      WeylAlgebra.X ℂ (Fin.castAdd 3 (1 : Fin 2).castSucc) := rfl
  have h4 : (WeylAlgebra.X ℂ (4 : Fin 6) : WeylAlgebra ℂ (Fin 6)) =
      WeylAlgebra.X ℂ (Fin.natAdd 3 (1 : Fin 2).castSucc) := rfl
  have h3 : (WeylAlgebra.X ℂ (3 : Fin 6) : WeylAlgebra ℂ (Fin 6)) =
      WeylAlgebra.X ℂ (Fin.natAdd 3 (0 : Fin 2).castSucc) := rfl
  have h2 : (WeylAlgebra.D ℂ (2 : Fin 6) : WeylAlgebra ℂ (Fin 6)) =
      WeylAlgebra.D ℂ (Fin.castAdd 3 (Fin.last 2)) := rfl
  calc
    WeylAlgebra.X ℂ (1 : Fin 6) ^ (m + 1) *
        (WeylAlgebra.X ℂ 1 * WeylAlgebra.X ℂ 4 * WeylAlgebra.D ℂ 2 ^ (m + 1) +
          ((m + 1 : ℕ) : ℂ) • (WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 2 ^ m))
      = (WeylAlgebra.X ℂ (1 : Fin 6) ^ (m + 1) * WeylAlgebra.X ℂ 1) *
          (WeylAlgebra.X ℂ 4 * WeylAlgebra.D ℂ 2 ^ (m + 1)) +
          ((m + 1 : ℕ) : ℂ) •
            (WeylAlgebra.X ℂ 1 ^ (m + 1) * (WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 2 ^ m)) := by
        rw [mul_add, mul_smul_comm]; simp only [mul_assoc]
    _ = _ := by
        rw [← pow_succ, h1, h4, h3, h2, ← mul_assoc, ← mul_assoc]

private noncomputable def prodTestReal6
    (φ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℝ))
    (φ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ)) :
    𝓓((⊤ : TopologicalSpace.Opens XReal6), ℝ) :=
  xReal6Equiv.symm.transportTestFunction (Set.mapsTo_univ xReal6Equiv.symm _)
    (((splitLastCLE 2).symm.transportTestFunction (Set.mapsTo_univ (splitLastCLE 2).symm _)
      (TestFunction.prodSMulCLM (V := (⊤ : TopologicalSpace.Opens ((Fin 2 → ℂ) × ℂ)))
        φ₂ Set.univ_prod_univ.le φ₁) :
      𝓓((⊤ : TopologicalSpace.Opens (Fin 3 → ℂ)), ℝ)))

private lemma postcomp_transport_prodTestReal6
    (φ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℝ))
    (φ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ)) :
    xReal6Equiv.transportTestFunction (Set.mapsTo_univ xReal6Equiv _)
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM (prodTestReal6 φ₁ φ₂)) =
      TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
        (((splitLastCLE 2).symm.transportTestFunction (Set.mapsTo_univ (splitLastCLE 2).symm _)
          (TestFunction.prodSMulCLM (V := (⊤ : TopologicalSpace.Opens ((Fin 2 → ℂ) × ℂ)))
            φ₂ Set.univ_prod_univ.le φ₁) :
          𝓓((⊤ : TopologicalSpace.Opens (Fin 3 → ℂ)), ℝ))) := by
  ext w
  rw [ContinuousLinearEquiv.transportTestFunction_apply, TestFunction.postcompCLM_apply,
    Function.comp_apply, Complex.ofRealCLM_apply, TestFunction.postcompCLM_apply,
    Function.comp_apply, Complex.ofRealCLM_apply]
  simp [prodTestReal6]

private lemma tauchiT0_pairing_zero
    (φ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℝ))
    (φ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ)) :
    tauchiT0 0 (prodTestReal6 φ₁ φ₂) =
      ((1 : ℂ) / (-2 * Complex.I)) *
        (∫ w₁ : Fin 2 → ℂ, w₁ 1 ^ (0 + 1) * star (w₁ 1) * (φ₁ w₁ : ℂ) ∂volume) *
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂ 0) := by
  have hcomp :
      tauchiT0 0 (prodTestReal6 φ₁ φ₂) =
        (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℂ))
            (WeylAlgebra.X ℂ (Fin.castAdd 3 (1 : Fin 2).castSucc) ^ 1 *
              WeylAlgebra.X ℂ (Fin.natAdd 3 (1 : Fin 2).castSucc) *
              WeylAlgebra.D ℂ (Fin.castAdd 3 (Fin.last 2)) ^ 0)
            (wirtingerDeltaBase 2)).complexPairing
          (prodTestComplex6 (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₁)
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂)) := by
    rw [tauchiT0_eq_byxN3ToDist, sectionTlN3_zero, map_smul, byxN3ToDist_delta36,
      weylN3_smul_dist_eq, deltaZ3ConjDist_def, wirtingerDelta_def,
      ← transportDistEquiv_wirtingerAlgHom, ← Distribution.complexPairing_postcompCLM_ofRealCLM,
      complexPairing_transportDistEquiv, postcomp_transport_prodTestReal6, prodTestComplex6_ofReal]
    have h1 : (WeylAlgebra.X ℂ (1 : Fin 6) : WeylAlgebra ℂ (Fin 6)) =
        WeylAlgebra.X ℂ (Fin.castAdd 3 (1 : Fin 2).castSucc) := rfl
    have h4 : (WeylAlgebra.X ℂ (4 : Fin 6) : WeylAlgebra ℂ (Fin 6)) =
        WeylAlgebra.X ℂ (Fin.natAdd 3 (1 : Fin 2).castSucc) := rfl
    rw [h1, h4, pow_one, pow_zero, mul_one]
  rw [hcomp, complexPairing_wirtinger_X1pow_Xconj_D2pow_prod6 1 0 1,
    complexPairing_wirtingerDeltaBase6_prodTest, Function.iterate_zero_apply]
  congr 2
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w₁ ↦ ?_)
  rw [mulConjCoordTest2_apply, mulCoordTest2_iter]
  simp only [TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply]
  ring

private lemma tauchiT0_pairing_succ (m : ℕ)
    (φ₁ : 𝓓((⊤ : TopologicalSpace.Opens (Fin 2 → ℂ)), ℝ))
    (φ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ)) :
    tauchiT0 (m + 1) (prodTestReal6 φ₁ φ₂) =
      ((1 : ℂ) / (-2 * Complex.I)) *
        (∫ w₁ : Fin 2 → ℂ,
          w₁ 1 ^ (m + 1 + 1) * star (w₁ 1) * (φ₁ w₁ : ℂ) ∂volume) *
        ((wirtingerAdjDTest6^[m + 1]
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂)) 0) +
      ((m + 1 : ℕ) : ℂ) * (((1 : ℂ) / (-2 * Complex.I)) *
        (∫ w₁ : Fin 2 → ℂ,
          mulConjCoordTest2 0 ((mulCoordTest2 1)^[m + 1]
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₁)) w₁ ∂volume) *
        ((wirtingerAdjDTest6^[m]
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂)) 0)) := by
  have hbase :
      tauchiT0 (m + 1) (prodTestReal6 φ₁ φ₂) =
        (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℂ))
            (WeylAlgebra.X ℂ (1 : Fin 6) ^ (m + 1) *
              (WeylAlgebra.X ℂ 1 * WeylAlgebra.X ℂ 4 * WeylAlgebra.D ℂ 2 ^ (m + 1) +
                ((m + 1 : ℕ) : ℂ) • (WeylAlgebra.X ℂ 3 * WeylAlgebra.D ℂ 2 ^ m)))
            (wirtingerDeltaBase 2)).complexPairing
          (prodTestComplex6 (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₁)
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂)) := by
    rw [tauchiT0_eq_byxN3ToDist, sectionTlN3_succ_eq_sum_deriv m, map_smul,
      byxN3ToDist_delta36, weylN3_smul_dist_eq, deltaZ3ConjDist_def, wirtingerDelta_def,
      ← transportDistEquiv_wirtingerAlgHom, ← Distribution.complexPairing_postcompCLM_ofRealCLM,
      complexPairing_transportDistEquiv, postcomp_transport_prodTestReal6, prodTestComplex6_ofReal]
  have hsplit :
      tauchiT0 (m + 1) (prodTestReal6 φ₁ φ₂) =
        (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℂ))
            (WeylAlgebra.X ℂ (Fin.castAdd 3 (1 : Fin 2).castSucc) ^ (m + 2) *
              WeylAlgebra.X ℂ (Fin.natAdd 3 (1 : Fin 2).castSucc) *
              WeylAlgebra.D ℂ (Fin.castAdd 3 (Fin.last 2)) ^ (m + 1))
            (wirtingerDeltaBase 2)).complexPairing
          (prodTestComplex6 (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₁)
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂)) +
        ((m + 1 : ℕ) : ℂ) *
          (wirtingerAlgHom (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℂ))
              (WeylAlgebra.X ℂ (Fin.castAdd 3 (1 : Fin 2).castSucc) ^ (m + 1) *
                WeylAlgebra.X ℂ (Fin.natAdd 3 (0 : Fin 2).castSucc) *
                WeylAlgebra.D ℂ (Fin.castAdd 3 (Fin.last 2)) ^ m)
              (wirtingerDeltaBase 2)).complexPairing
            (prodTestComplex6 (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₁)
              (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂)) := by
    rw [hbase, tauchiT0_succ_op m, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, Distribution.complexPairing_add, Distribution.complexPairing_smul]
  rw [hsplit, complexPairing_wirtinger_X1pow_Xconj_D2pow_prod6 (m + 2) (m + 1) 1,
    complexPairing_wirtinger_X1pow_Xconj_D2pow_prod6 (m + 1) m 0,
    complexPairing_wirtingerDeltaBase6_prodTest, complexPairing_wirtingerDeltaBase6_prodTest]
  congr 3
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w₁ ↦ ?_)
  rw [mulConjCoordTest2_apply, mulCoordTest2_iter]
  simp only [TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply]
  ring

/-- Every Tauchi distribution $T_0^l$ on $X_\mathbb{R} \subset \mathbb{C}^6$ is nonzero
(`main.tex` line 788). -/
theorem tauchiT0_ne_zero (l : ℕ) : tauchiT0 l ≠ 0 := by
  let w₀ : Fin 2 → ℂ := ![0, 1]
  let V₁ : Set (Fin 2 → ℂ) := {w | 0 < (w 1 ^ (l + 1) * star (w 1)).re}
  have hV₁_open : IsOpen V₁ :=
    isOpen_lt continuous_const (Complex.continuous_re.comp
      (((continuous_apply 1).pow (l + 1)).mul (continuous_star.comp (continuous_apply 1))))
  have hw₀V₁ : w₀ ∈ V₁ := by
    change 0 < (w₀ 1 ^ (l + 1) * star (w₀ 1)).re
    simp [w₀]
  obtain ⟨φ₁, hφ₁_supp, hφ₁_nonneg, hφ₁_int⟩ :=
    TestFunction.exists_nonneg_integral_eq_one (E := Fin 2 → ℂ)
      (Ω := (⊤ : TopologicalSpace.Opens (Fin 2 → ℂ))) (n := ⊤) (μ := volume)
      hV₁_open ⟨w₀, hw₀V₁⟩ (Set.subset_univ V₁)
  let b₂ : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g₂ : ℂ → ℝ := fun z ↦ b₂ z * z.re ^ l
  have hg₂_cd : ContDiff ℝ (⊤ : ℕ∞) g₂ :=
    b₂.contDiff.mul ((Complex.reCLM.contDiff).pow l)
  have hg₂_supp : HasCompactSupport g₂ := b₂.hasCompactSupport.mul_right
  let φ₂ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ) := ⟨g₂, hg₂_cd, hg₂_supp, Set.subset_univ _⟩
  have hint_ne : ∫ w₁ : Fin 2 → ℂ, w₁ 1 ^ (l + 1) * star (w₁ 1) * (φ₁ w₁ : ℂ) ∂volume ≠ 0 := by
    intro h0
    let f : (Fin 2 → ℂ) → ℝ := fun w₁ ↦ (w₁ 1 ^ (l + 1) * star (w₁ 1)).re * φ₁ w₁
    have hf_cont : Continuous f :=
      (Complex.continuous_re.comp
        (((continuous_apply 1).pow (l + 1)).mul (continuous_star.comp (continuous_apply 1)))).mul
        φ₁.continuous
    have hf_supp : HasCompactSupport f := φ₁.hasCompactSupport.mul_left
    have hf_nonneg : 0 ≤ f := fun w₁ ↦ by
      change 0 ≤ f w₁
      by_cases hw : w₁ ∈ tsupport (φ₁ : (Fin 2 → ℂ) → ℝ)
      · exact mul_nonneg (le_of_lt (hφ₁_supp hw)) (hφ₁_nonneg w₁)
      · simp [f, image_eq_zero_of_notMem_tsupport hw]
    have hφ₁_ne : ∃ wstar, φ₁ wstar ≠ 0 := by
      by_contra hall; push Not at hall
      have hint0 : ∫ w₁ : Fin 2 → ℂ, φ₁ w₁ ∂volume = 0 :=
        MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall hall)
      linarith
    obtain ⟨wstar, hwstar⟩ := hφ₁_ne
    have hwstar_supp : wstar ∈ V₁ := hφ₁_supp (subset_tsupport _ hwstar)
    have hf_pos_pt : f wstar ≠ 0 := mul_ne_zero (ne_of_gt hwstar_supp) hwstar
    have hf_int_pos : 0 < ∫ w₁ : Fin 2 → ℂ, f w₁ ∂volume :=
      MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hf_cont
        (hf_cont.integrable_of_hasCompactSupport hf_supp) hf_nonneg hf_pos_pt
    have hf_eq : ∫ w₁ : Fin 2 → ℂ, f w₁ ∂volume =
        (∫ w₁ : Fin 2 → ℂ, w₁ 1 ^ (l + 1) * star (w₁ 1) * (φ₁ w₁ : ℂ) ∂volume).re := by
      have hintC :
          Integrable (fun w₁ : Fin 2 → ℂ ↦ w₁ 1 ^ (l + 1) * star (w₁ 1) * (φ₁ w₁ : ℂ)) volume := by
        refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · exact (((continuous_apply 1).pow (l + 1)).mul
            (continuous_star.comp (continuous_apply 1))).mul
            (Complex.continuous_ofReal.comp φ₁.continuous)
        · exact (φ₁.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
      have hcomm := Complex.reCLM.integral_comp_comm hintC
      have hL : (fun w₁ ↦ Complex.reCLM (w₁ 1 ^ (l + 1) * star (w₁ 1) * (φ₁ w₁ : ℂ))) = f := by
        ext w₁
        simp only [Complex.reCLM_apply, f]
        rw [mul_comm _ (φ₁ w₁ : ℂ),
          show (φ₁ w₁ : ℂ) * (w₁ 1 ^ (l + 1) * star (w₁ 1)) =
            (φ₁ w₁ : ℝ) • (w₁ 1 ^ (l + 1) * star (w₁ 1)) by simp [Complex.real_smul],
          Complex.smul_re, smul_eq_mul, mul_comm]
      rw [← hL, hcomm]; rfl
    rw [hf_eq, h0, Complex.zero_re] at hf_int_pos
    exact lt_irrefl 0 hf_int_pos
  have hball_nhds : Metric.closedBall (0 : ℂ) b₂.rIn ∈ 𝓝 (0 : ℂ) :=
    Metric.closedBall_mem_nhds 0 b₂.rIn_pos
  have hφ₂_nhds :
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂ : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ (z.re : ℂ) ^ l := by
    filter_upwards [hball_nhds] with z hz
    simp only [TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply]
    change ((b₂ z * z.re ^ l : ℝ) : ℂ) = (z.re : ℂ) ^ l
    rw [b₂.one_of_mem_closedBall hz, one_mul, Complex.ofReal_pow]
  have hpref_ne : ((1 : ℂ) / (-2 * Complex.I)) ≠ 0 := by norm_num [Complex.I_ne_zero]
  have hval_ne : tauchiT0 l (prodTestReal6 φ₁ φ₂) ≠ 0 := by
    cases l with
    | zero =>
      rw [tauchiT0_pairing_zero φ₁ φ₂]
      have hφ₂0 : (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂) 0 = 1 := by
        have h0 := hφ₂_nhds.eq_of_nhds
        simpa using h0
      rw [hφ₂0, mul_one]
      exact mul_ne_zero hpref_ne hint_ne
    | succ m =>
      rw [tauchiT0_pairing_succ m φ₁ φ₂]
      have hiter_m := wirtingerAdjDTest6_iter_rePow_zero (m + 1) hφ₂_nhds m (Nat.le_succ m)
      have hm0 :
          (wirtingerAdjDTest6^[m] (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂)) 0 =
            0 := by
        have h0 := hiter_m.eq_of_nhds
        simp only [Nat.add_sub_cancel_left, pow_one, Complex.zero_re, Complex.ofReal_zero,
          mul_zero] at h0
        exact h0
      have hiter_m1 := wirtingerAdjDTest6_iter_rePow_zero (m + 1) hφ₂_nhds (m + 1) le_rfl
      have hm1_ne :
          (wirtingerAdjDTest6^[m + 1]
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ₂)) 0 ≠ 0 := by
        have h0 := hiter_m1.eq_of_nhds
        simp only [Nat.sub_self, pow_zero, Complex.zero_re, Complex.ofReal_zero, mul_one,
          Nat.descFactorial_self] at h0
        rw [h0]
        exact mul_ne_zero (pow_ne_zero (m + 1) (by norm_num))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)))
      rw [hm0, mul_zero, mul_zero, add_zero]
      exact mul_ne_zero (mul_ne_zero hpref_ne hint_ne) hm1_ne
  intro h0
  rw [h0, zero_apply] at hval_ne
  exact hval_ne rfl

/-- Linear independence of the family $\{T_0^l\}_{l \in \mathbb{N}}$ in
$\mathcal{D}'(X_\mathbb{R})$ (`main.tex` line 788). -/
theorem linearIndependent_tauchiT0 : LinearIndependent ℂ tauchiT0 :=
  (iSupIndep_solI1N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ)).linearIndependent
    (solI1N3 _) tauchiT0_mem_solI1N3 tauchiT0_ne_zero

/-- Disproof of the printed $\mathfrak{h}_{3\mathbb{R}}$-invariance claim (`main.tex` lines 751,
774, 790–801) under `charChiN3Printed`: witnessed by the identity matrix
$I_6 \in \mathfrak{h}_{3\mathbb{R}}$, for which
$(\rho - \chi^{\mathrm{print}})(I_6) T_0^l = T_0^l \neq 0$. -/
theorem not_tauchiT0_relInvariant_charChiN3Printed (l : ℕ) :
    ¬ ∀ (A : Matrix (Fin 6) (Fin 6) ℂ) (hA : A ∈ h3N3Real),
      rhoSubChi 6 charChiN3Printed ⟨A, ((mem_h3N3Real_iff_inf A).mp hA).1⟩ • tauchiT0 l = 0 := by
  intro hall
  have h1 := hall 1 one_mem_h3N3Real
  have hdiff :
      rhoSubChi 6 charChiN3Printed ⟨1, ((mem_h3N3Real_iff_inf 1).mp one_mem_h3N3Real).1⟩ =
        rhoSubChi 6 charChiN3 ⟨1, ((mem_h3N3Real_iff_inf 1).mp one_mem_h3N3Real).1⟩ + 1 := by
    simp [rhoSubChi_def, charChiN3Printed_apply, charChiN3_apply]
  rw [hdiff, add_smul, one_smul, tauchiT0_relInvariant_h3N3Real l one_mem_h3N3Real,
    zero_add] at h1
  exact tauchiT0_ne_zero l h1

/-- Concrete distributional specialization of the solution-space diagram theorem for $n = 3$
(`main.tex` line 781) to $\mathcal{D}'(X_\mathbb{R})$. -/
theorem diagram_solutionSpaces_n3_dist :
    (solI3N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) ≤
        solH3N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ)) ∧
      (⨆ l : ℕ, solH1N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) l ≤
        solH3N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ)) ∧
      (⨆ l : ℕ, solI1N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) l ≤
        solI3N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ)) ∧
      (⨆ l : ℕ, solI1N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) l ≤
        ⨆ l : ℕ, solH1N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ) l) ∧
      iSupIndep (solH1N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ)) ∧
      iSupIndep (solI1N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ)) ∧
      Function.Injective
        (DirectSum.coeLinearMap (solH1N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ))) ∧
      Function.Injective
        (DirectSum.coeLinearMap (solI1N3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ))) :=
  diagram_solutionSpaces_n3 𝓓'((⊤ : TopologicalSpace.Opens XReal6), ℂ)

end TauchiN3

end Papers.arxiv_2402_17340
