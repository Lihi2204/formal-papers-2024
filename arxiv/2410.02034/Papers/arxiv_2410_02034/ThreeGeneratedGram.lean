module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod A. Afanasev, "On axial algebras
   with $3$ eigenvalues", arXiv:2410.02034, https://arxiv.org/abs/2410.02034, DOI:
   https://doi.org/10.1016/j.jalgebra.2026.06.008.. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02034.FrobeniusForm
public import Papers.arxiv_2410_02034.TwoDimModels
public import Papers.arxiv_2410_02034.ThreeGeneratedSpan

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Section 3: Self-Adjointness of Miyamoto Involutions and Gram Matrix (`arXiv:2410.02034`)

Formalization of Lemma 4 and Proposition 8 (Table 2 Gram matrix) from Section 3 of Vsevolod A.
Afanasev, *"On axial algebras with $3$ eigenvalues"* (`arXiv:2410.02034`), over arbitrary fields
`K` (including `char K = 2`):
- **Lemma 4** (`lemma_4_frobenius_miyamoto_selfAdj`): self-adjointness of every Miyamoto
  involution with respect to any Frobenius form `B`.
- **Proposition 8** (`prop_8_gram_matrix`, `prop_8_gram_matrix_symm`, `prop_8_gram_entry_ab_bac`,
  `prop_8_gram_entry_bac_cab`): exact Gram matrix values for all 45 upper-triangular and all 81
  entries on `threeGenBasis`, including the repaired `(3, 7)` and `(7, 8)` entries.
- **Counterexamples to literal printed Table 2 entries**:
  - `prop_8_table2_ab_bac_literal_false` on `TwoDimAlphaAlg ℚ (1 / 2) 3` (`1` vs. printed `-1`);
  - `prop_8_table2_bac_cab_literal_false` on `Matsuo3C ℚ (-1)` (`-1 / 2` vs. printed `-2`).
- **Non-vacuity witness** (`prop_8_witness`): `Matsuo3C ℚ (-1)` as a genuine 3-dimensional
  3-generated primitive $\mathcal{J}(0, -1)$-axial algebra satisfying `StarCondition`.
-/

public section

namespace Papers.arxiv_2410_02034

open AxialAlgebra

section Lemma4

/-- **Lemma 4**: Every Miyamoto involution $\tau_a$ associated to a primitive axis $a$ is
self-adjoint with respect to any Frobenius form $B$: $B(\tau_a(x), y) = B(x, \tau_a(y))$. -/
theorem lemma_4_frobenius_miyamoto_selfAdj {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {G : GradedFusionLaw K} {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
    {a : A} (ha : IsPrimitiveAxis G.toFusionLaw a) (x y : A) :
    B (miyamoto ha x) y = B x (miyamoto ha y) := by
  rw [← frobenius_miyamoto hB ha (miyamoto ha x) y, miyamoto_involutive]

end Lemma4

section GramDefs

/-- Scalar helper $\varepsilon_{\alpha,\beta}(r) = -\frac{2r(\alpha - 1) + \alpha + \beta}
{\alpha - \beta}$ encoding `epsCoeff` purely in terms of the Frobenius pairing `r`. -/
def epsScalar {K : Type*} [Field K] (α β r : K) : K :=
  -((2 * r * (α - 1) + (α + β)) / (α - β))

theorem epsScalar_def {K : Type*} [Field K] (α β r : K) :
    epsScalar α β r = -((2 * r * (α - 1) + (α + β)) / (α - β)) := by rw [epsScalar]

section BasisDefs
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
  [SMulCommClass K A A] {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a b c : A}
  (ha : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw a)
  (hb : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw b)
  (hc : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw c)

/-- Ordered nine-element Miyamoto spanning list
`[a, b, c, [a]b, [a]c, [b]c, [a, b]c, [b, a]c, [c, a]b]` for a 3-generated axial algebra. -/
@[expose] noncomputable def threeGenBasis (i : Fin 9) : A :=
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => miyamoto ha b | 4 => miyamoto ha c
  | 5 => miyamoto hb c | 6 => miyamoto ha (miyamoto hb c)
  | 7 => miyamoto hb (miyamoto ha c) | _ => miyamoto hc (miyamoto ha b)

theorem threeGenBasis_eq_vec :
    threeGenBasis ha hb hc =
      ![a, b, c, miyamoto ha b, miyamoto ha c, miyamoto hb c,
        miyamoto ha (miyamoto hb c), miyamoto hb (miyamoto ha c),
        miyamoto hc (miyamoto ha b)] := by ext i; fin_cases i <;> rfl

@[simp] theorem threeGenBasis_zero : threeGenBasis ha hb hc 0 = a := rfl
@[simp] theorem threeGenBasis_one : threeGenBasis ha hb hc 1 = b := rfl
@[simp] theorem threeGenBasis_two : threeGenBasis ha hb hc 2 = c := rfl
@[simp] theorem threeGenBasis_three : threeGenBasis ha hb hc 3 = miyamoto ha b := rfl
@[simp] theorem threeGenBasis_four : threeGenBasis ha hb hc 4 = miyamoto ha c := rfl
@[simp] theorem threeGenBasis_five : threeGenBasis ha hb hc 5 = miyamoto hb c := rfl
@[simp] theorem threeGenBasis_six : threeGenBasis ha hb hc 6 = miyamoto ha (miyamoto hb c) := rfl
@[simp] theorem threeGenBasis_seven : threeGenBasis ha hb hc 7 = miyamoto hb (miyamoto ha c) := rfl
@[simp] theorem threeGenBasis_eight : threeGenBasis ha hb hc 8 = miyamoto hc (miyamoto ha b) := rfl

end BasisDefs

/-- Exact upper-triangular entries `(i ≤ j)` of the Proposition 8 Gram matrix (repaired at
`(3, 7)` and `(7, 8)`). -/
def threeGenGramUpper {K : Type*} [Field K] (α β δ θ γ ω : K) (i j : Fin 9) : K :=
  let eab := epsScalar α β δ; let eac := epsScalar α β θ; let ebc := epsScalar α β γ
  let ab_c := ω - eab * (θ - γ)
  let etab_c := epsScalar α β ab_c; let etba_c := epsScalar α β ω
  let g18 := eab * γ + θ - eab * ω - ebc * (ab_c - (δ - eab * (δ - 1)))
  let g45 := ebc * θ + δ - ebc * (ω - ebc * (θ - δ)) - eac * (ω - (γ - ebc * (γ - 1)))
  let g47 := (1 - etab_c) * ab_c + etab_c
  let g58 := ebc * ab_c + δ - eab * (δ - 1) - ebc * g18
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => δ | 0, 2 => θ | 0, 3 => δ | 0, 4 => θ | 0, 5 => ω | 0, 6 => ω
  | 0, 7 => eab * θ + γ - eab * ab_c | 0, 8 => eac * δ + γ - eac * ab_c
  | 1, 1 => 1 | 1, 2 => γ | 1, 3 => δ - eab * (δ - 1) | 1, 4 => ab_c | 1, 5 => γ
  | 1, 6 => θ - eab * (ω - γ) | 1, 7 => ab_c | 1, 8 => g18
  | 2, 2 => 1 | 2, 3 => ab_c | 2, 4 => θ - eac * (θ - 1) | 2, 5 => γ - ebc * (γ - 1)
  | 2, 6 => g45 | 2, 7 => g45 | 2, 8 => ab_c
  | 3, 3 => 1 | 3, 4 => γ | 3, 5 => θ - eab * (ω - γ) | 3, 6 => γ
  | 3, 7 => θ + eab * ab_c - eab * (eab * θ + γ) + eab ^ 2 * ab_c
  | 3, 8 => etab_c * (1 - ab_c) - eab * (θ - γ) + ω
  | 4, 4 => 1 | 4, 5 => g45 | 4, 6 => γ - ebc * (γ - 1) | 4, 7 => g47
  | 4, 8 => etab_c * (γ - (θ - eac * (θ - 1))) + g45
  | 5, 5 => 1 | 5, 6 => etba_c * (1 - ω) + ω | 5, 7 => θ - eac * (θ - 1) | 5, 8 => g58
  | 6, 6 => 1 | 6, 7 => etab_c * (γ - θ - ebc * (γ - 1) + eab * (ω - γ)) + g58
  | 6, 8 => etab_c * (γ - g45) + θ - eac * (θ - 1)
  | 7, 7 => 1
  | 7, 8 => etba_c * (θ - g45) + γ - ebc * (γ - 1) +
      eab * (ebc * (ab_c - g45) + θ - eac * (θ - 1) - g47 -
        eac * (γ + eab * (θ - ab_c) - g45))
  | 8, 8 => 1
  | _, _ => 0

/-- Symmetrized `9 × 9` Gram matrix entry of Proposition 8 for all `(i, j) : Fin 9 × Fin 9`. -/
def threeGenGramEntry {K : Type*} [Field K] (α β δ θ γ ω : K) (i j : Fin 9) : K :=
  if i ≤ j then threeGenGramUpper α β δ θ γ ω i j else threeGenGramUpper α β δ θ γ ω j i

theorem threeGenGramEntry_def {K : Type*} [Field K] (α β δ θ γ ω : K) (i j : Fin 9) :
    threeGenGramEntry α β δ θ γ ω i j =
      if i ≤ j then threeGenGramUpper α β δ θ γ ω i j
      else threeGenGramUpper α β δ θ γ ω j i := by rw [threeGenGramEntry]

theorem threeGenGramEntry_of_le {K : Type*} [Field K] (α β δ θ γ ω : K) {i j : Fin 9}
    (hij : i ≤ j) : threeGenGramEntry α β δ θ γ ω i j = threeGenGramUpper α β δ θ γ ω i j := by
  rw [threeGenGramEntry_def, ite_eq_left_iff.mpr fun h ↦ (h hij).elim]

theorem threeGenGramEntry_symm {K : Type*} [Field K] (α β δ θ γ ω : K) (i j : Fin 9) :
    threeGenGramEntry α β δ θ γ ω i j = threeGenGramEntry α β δ θ γ ω j i := by
  rw [threeGenGramEntry_def, threeGenGramEntry_def]; split_ifs with h1 h2 h2 <;> try rfl
  · cases le_antisymm h1 h2; rfl
  · exact absurd (le_of_not_ge h1) h2

end GramDefs

section Proposition8

section GramHelpers
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
  [SMulCommClass K A A] {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β}
  {B : LinearMap.BilinForm K A} (hB : IsFrobeniusForm B)
  (hB_axis : ∀ ⦃x : A⦄ (hx : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw x) (y : A),
    B x y = axisProj hx y)
  (hStar : StarCondition A α β hα1 hβ1 hαβ)

include hB_axis in
private lemma gram_self {x : A} (hx : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw x) :
    B x x = 1 := by rw [hB_axis hx x, axisProj_self]
include hB in
private lemma gram_axis_miy {x : A} (hx : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw x)
    (y : A) : B x (miyamoto hx y) = B x y := by
  rw [← lemma_4_frobenius_miyamoto_selfAdj hB hx x y,
    miyamoto_self hx (threeEigenFusionLaw_pos hα1 hβ1 hαβ ▸ by simp)]
include hB_axis in
private lemma gram_eps_eq {x : A} (hx : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw x)
    (y : A) : epsCoeff hx y = epsScalar α β (B x y) := by
  rw [epsCoeff_apply, epsScalar_def, hB_axis hx y]
include hB_axis hStar in
private lemma gram_miy_swap {x y : A}
    (hx : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw x)
    (hy : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw y) :
    miyamoto hy x = miyamoto hx y - epsScalar α β (B x y) • (y - x) := by
  have hsub := miyamoto_sub_miyamoto hx hy ((starCondition_iff _ _ _ _ _ _).mp hStar hy hx)
  rw [gram_eps_eq hB_axis hx y] at hsub; linear_combination (norm := abel) -hsub

section GramCore
include hB hB_axis hStar
private lemma gram_miy_self {x y : A}
    (hx : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw x)
    (hy : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw y) :
    miyamoto hy (miyamoto hx y) =
      epsScalar α β (B x y) • y + x - epsScalar α β (B x y) • miyamoto hy x := by
  have h := miyamoto_miyamoto_self hy hx ((starCondition_iff _ _ _ _ _ _).mp hStar hx hy)
  rwa [gram_eps_eq hB_axis hy x, hB.isSymm.eq y x] at h
private lemma gram_y_xy {x y : A}
    (hx : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw x)
    (hy : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw y) :
    B y (miyamoto hx y) = B x y - epsScalar α β (B x y) * (B x y - 1) := by
  have hxy : miyamoto hx y = miyamoto hy x + epsScalar α β (B x y) • (y - x) := by
    have h := gram_miy_swap hB_axis hStar hx hy; linear_combination (norm := abel) -h
  rw [hxy, map_add, map_smul, map_sub, smul_eq_mul, gram_axis_miy hB hy x,
    gram_self hB_axis hy, hB.isSymm.eq y x]; ring

variable {a b c : A}
  (ha : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw a)
  (hb : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw b)
  (hc : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw c)
private lemma gram_ab_c :
    B (miyamoto ha b) c = B a (miyamoto hb c) - epsScalar α β (B a b) * (B a c - B b c) := by
  have hab : miyamoto ha b = miyamoto hb a + epsScalar α β (B a b) • (b - a) := by
    have h := gram_miy_swap hB_axis hStar ha hb; linear_combination (norm := abel) -h
  rw [hab, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sub,
    LinearMap.sub_apply, smul_eq_mul, lemma_4_frobenius_miyamoto_selfAdj hB hb a c]; ring
private lemma gram_ab_bc :
    B (miyamoto ha b) (miyamoto hb c) =
      B a c - epsScalar α β (B a b) * (B a (miyamoto hb c) - B b c) := by
  have hab : miyamoto ha b = miyamoto hb a + epsScalar α β (B a b) • (b - a) := by
    have h := gram_miy_swap hB_axis hStar ha hb; linear_combination (norm := abel) -h
  rw [hab, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sub,
    LinearMap.sub_apply, smul_eq_mul, frobenius_miyamoto hB hb a c, gram_axis_miy hB hb c]; ring
include hc in
private lemma gram_ac_bc :
    let δ := B a b; let θ := B a c; let γ := B b c; let ω := B a (miyamoto hb c)
    B (miyamoto ha c) (miyamoto hb c) =
      epsScalar α β γ * θ + δ - epsScalar α β γ * (ω - epsScalar α β γ * (θ - δ)) -
        epsScalar α β θ * (ω - (γ - epsScalar α β γ * (γ - 1))) := by
  dsimp only
  have hac : miyamoto ha c = miyamoto hc a + epsScalar α β (B a c) • (c - a) := by
    have h := gram_miy_swap hB_axis hStar ha hc; linear_combination (norm := abel) -h
  rw [hac, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sub,
    LinearMap.sub_apply, smul_eq_mul, lemma_4_frobenius_miyamoto_selfAdj hB hc a (miyamoto hb c),
    gram_miy_self hB hB_axis hStar hb hc, map_sub, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, gram_miy_swap hB_axis hStar hb hc, map_sub, map_smul, map_sub, smul_eq_mul,
    gram_y_xy hB hB_axis hStar hb hc]; ring
private lemma gram_18 :
    let δ := B a b; let θ := B a c; let γ := B b c; let ω := B a (miyamoto hb c)
    let eab := epsScalar α β δ; let ebc := epsScalar α β γ
    B b (miyamoto hc (miyamoto ha b)) =
      eab * γ + θ - eab * ω - ebc * (ω - eab * (θ - γ) - (δ - eab * (δ - 1))) := by
  dsimp only
  rw [← lemma_4_frobenius_miyamoto_selfAdj hB hc b (miyamoto ha b),
    gram_miy_swap hB_axis hStar hb hc]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hB.isSymm.eq (miyamoto hb c) (miyamoto ha b), gram_ab_bc hB hB_axis hStar ha hb,
    hB.isSymm.eq c (miyamoto ha b), gram_ab_c hB hB_axis hStar ha hb,
    gram_y_xy hB hB_axis hStar ha hb]; ring
include hc in
private lemma gram_47 :
    let ab_c := B a (miyamoto hb c) - epsScalar α β (B a b) * (B a c - B b c)
    B (miyamoto ha c) (miyamoto hb (miyamoto ha c)) =
      (1 - epsScalar α β ab_c) * ab_c + epsScalar α β ab_c := by
  dsimp only
  rw [lemma_4_frobenius_miyamoto_selfAdj hB ha c (miyamoto hb (miyamoto ha c)),
    miyamoto_aba ha hb hc hStar]; simp only [map_add, map_smul, map_sub, smul_eq_mul]
  rw [gram_eps_eq hB_axis (ha.miyamoto hb) c, gram_self hB_axis hc,
    gram_axis_miy hB hc (miyamoto ha b), hB.isSymm.eq c (miyamoto ha b),
    gram_ab_c hB hB_axis hStar ha hb]; ring
private lemma gram_58 :
    let δ := B a b; let θ := B a c; let γ := B b c; let ω := B a (miyamoto hb c)
    let eab := epsScalar α β δ; let ebc := epsScalar α β γ; let ab_c := ω - eab * (θ - γ)
    let g18 := eab * γ + θ - eab * ω - ebc * (ab_c - (δ - eab * (δ - 1)))
    B (miyamoto hb c) (miyamoto hc (miyamoto ha b)) =
      ebc * ab_c + δ - eab * (δ - 1) - ebc * g18 := by
  dsimp only
  rw [← lemma_4_frobenius_miyamoto_selfAdj hB hc (miyamoto hb c) (miyamoto ha b),
    gram_miy_self hB hB_axis hStar hb hc]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [lemma_4_frobenius_miyamoto_selfAdj hB hc b (miyamoto ha b),
    hB.isSymm.eq c (miyamoto ha b), gram_ab_c hB hB_axis hStar ha hb,
    gram_y_xy hB hB_axis hStar ha hb, gram_18 hB hB_axis hStar ha hb hc]; ring
private lemma gram_ac_ba :
    B (miyamoto ha c) (miyamoto hb a) =
      B b c + epsScalar α β (B a b) *
        (B a c - (B a (miyamoto hb c) - epsScalar α β (B a b) * (B a c - B b c))) := by
  rw [gram_miy_swap hB_axis hStar ha hb]; simp only [map_sub, map_smul, smul_eq_mul]
  rw [frobenius_miyamoto hB ha c b, hB.isSymm.eq c b, hB.isSymm.eq (miyamoto ha c) b,
    ← lemma_4_frobenius_miyamoto_selfAdj hB ha b c, gram_ab_c hB hB_axis hStar ha hb,
    hB.isSymm.eq (miyamoto ha c) a, gram_axis_miy hB ha c]; ring

private lemma gram_row0 (j : Fin 9) :
    B (threeGenBasis ha hb hc ⟨0, by decide⟩) (threeGenBasis ha hb hc j) =
      threeGenGramUpper α β (B a b) (B a c) (B b c) (B a (miyamoto hb c)) ⟨0, by decide⟩ j := by
  fin_cases j <;> dsimp [threeGenBasis, threeGenGramUpper] <;> try rfl
  · exact gram_self hB_axis ha
  · exact gram_axis_miy hB ha b
  · exact gram_axis_miy hB ha c
  · exact gram_axis_miy hB ha (miyamoto hb c)
  · rw [← lemma_4_frobenius_miyamoto_selfAdj hB hb a (miyamoto ha c),
      gram_miy_swap hB_axis hStar ha hb]
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [frobenius_miyamoto hB ha b c, ← lemma_4_frobenius_miyamoto_selfAdj hB ha b c,
      gram_ab_c hB hB_axis hStar ha hb, gram_axis_miy hB ha c]; ring
  · rw [← lemma_4_frobenius_miyamoto_selfAdj hB hc a (miyamoto ha b),
      gram_miy_swap hB_axis hStar ha hc]
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [frobenius_miyamoto hB ha c b, hB.isSymm.eq c b, hB.isSymm.eq c (miyamoto ha b),
      gram_ab_c hB hB_axis hStar ha hb, gram_axis_miy hB ha b]; ring
private lemma gram_row1 {j : Fin 9} (h1j : (⟨1, by decide⟩ : Fin 9) ≤ j) :
    B (threeGenBasis ha hb hc ⟨1, by decide⟩) (threeGenBasis ha hb hc j) =
      threeGenGramUpper α β (B a b) (B a c) (B b c) (B a (miyamoto hb c)) ⟨1, by decide⟩ j := by
  fin_cases j <;> try exact absurd h1j (by decide)
  all_goals dsimp [threeGenBasis, threeGenGramUpper]
  · exact gram_self hB_axis hb
  · rfl
  · exact gram_y_xy hB hB_axis hStar ha hb
  · rw [← lemma_4_frobenius_miyamoto_selfAdj hB ha b c]; exact gram_ab_c hB hB_axis hStar ha hb
  · exact gram_axis_miy hB hb c
  · rw [← lemma_4_frobenius_miyamoto_selfAdj hB ha b (miyamoto hb c)]
    exact gram_ab_bc hB hB_axis hStar ha hb
  · rw [gram_axis_miy hB hb (miyamoto ha c), ← lemma_4_frobenius_miyamoto_selfAdj hB ha b c]
    exact gram_ab_c hB hB_axis hStar ha hb
  · exact gram_18 hB hB_axis hStar ha hb hc
private lemma gram_row2 {j : Fin 9} (h2j : (⟨2, by decide⟩ : Fin 9) ≤ j) :
    B (threeGenBasis ha hb hc ⟨2, by decide⟩) (threeGenBasis ha hb hc j) =
      threeGenGramUpper α β (B a b) (B a c) (B b c) (B a (miyamoto hb c)) ⟨2, by decide⟩ j := by
  fin_cases j <;> try exact absurd h2j (by decide)
  all_goals dsimp [threeGenBasis, threeGenGramUpper]
  · exact gram_self hB_axis hc
  · rw [hB.isSymm.eq]; exact gram_ab_c hB hB_axis hStar ha hb
  · exact gram_y_xy hB hB_axis hStar ha hc
  · exact gram_y_xy hB hB_axis hStar hb hc
  · rw [← lemma_4_frobenius_miyamoto_selfAdj hB ha c (miyamoto hb c)]
    exact gram_ac_bc hB hB_axis hStar ha hb hc
  · rw [← lemma_4_frobenius_miyamoto_selfAdj hB hb c (miyamoto ha c), hB.isSymm.eq]
    exact gram_ac_bc hB hB_axis hStar ha hb hc
  · rw [gram_axis_miy hB hc (miyamoto ha b), hB.isSymm.eq]; exact gram_ab_c hB hB_axis hStar ha hb
private lemma gram_row3 {j : Fin 9} (h3j : (⟨3, by decide⟩ : Fin 9) ≤ j) :
    B (threeGenBasis ha hb hc ⟨3, by decide⟩) (threeGenBasis ha hb hc j) =
      threeGenGramUpper α β (B a b) (B a c) (B b c) (B a (miyamoto hb c)) ⟨3, by decide⟩ j := by
  fin_cases j <;> try exact absurd h3j (by decide)
  all_goals dsimp [threeGenBasis, threeGenGramUpper]
  · rw [frobenius_miyamoto hB ha b b]; exact gram_self hB_axis hb
  · exact frobenius_miyamoto hB ha b c
  · exact gram_ab_bc hB hB_axis hStar ha hb
  · rw [frobenius_miyamoto hB ha b (miyamoto hb c)]; exact gram_axis_miy hB hb c
  · rw [← lemma_4_frobenius_miyamoto_selfAdj hB hb (miyamoto ha b) (miyamoto ha c),
      gram_miy_self hB hB_axis hStar ha hb, gram_miy_swap hB_axis hStar ha hb]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    rw [frobenius_miyamoto hB ha b c, ← lemma_4_frobenius_miyamoto_selfAdj hB ha b c,
      gram_ab_c hB hB_axis hStar ha hb, gram_axis_miy hB ha c]; ring
  · have hcab : miyamoto hc (miyamoto ha b) =
        miyamoto ha (miyamoto hb (miyamoto ha c)) -
          epsCoeff (ha.miyamoto hb) c • (c - miyamoto ha b) := by
      have haba := miyamoto_aba ha hb hc hStar; linear_combination (norm := abel) -haba
    rw [hcab]; simp only [map_sub, map_smul, smul_eq_mul]
    rw [frobenius_miyamoto hB ha b (miyamoto hb (miyamoto ha c)),
      gram_axis_miy hB hb (miyamoto ha c), ← lemma_4_frobenius_miyamoto_selfAdj hB ha b c,
      gram_eps_eq hB_axis (ha.miyamoto hb) c, gram_ab_c hB hB_axis hStar ha hb,
      frobenius_miyamoto hB ha b b, gram_self hB_axis hb]; ring
private lemma gram_row4 {j : Fin 9} (h4j : (⟨4, by decide⟩ : Fin 9) ≤ j) :
    B (threeGenBasis ha hb hc ⟨4, by decide⟩) (threeGenBasis ha hb hc j) =
      threeGenGramUpper α β (B a b) (B a c) (B b c) (B a (miyamoto hb c)) ⟨4, by decide⟩ j := by
  fin_cases j <;> try exact absurd h4j (by decide)
  all_goals dsimp [threeGenBasis, threeGenGramUpper]
  · rw [frobenius_miyamoto hB ha c c]; exact gram_self hB_axis hc
  · exact gram_ac_bc hB hB_axis hStar ha hb hc
  · rw [frobenius_miyamoto hB ha c (miyamoto hb c)]; exact gram_y_xy hB hB_axis hStar hb hc
  · exact gram_47 hB hB_axis hStar ha hb hc
  · rw [lemma_4_frobenius_miyamoto_selfAdj hB ha c (miyamoto hc (miyamoto ha b)),
      miyamoto_aba ha hc hb hStar]; simp only [map_add, map_smul, map_sub, smul_eq_mul]
    rw [gram_eps_eq hB_axis (ha.miyamoto hc) b, hB.isSymm.eq (miyamoto ha c) b,
      ← lemma_4_frobenius_miyamoto_selfAdj hB ha b c, gram_ab_c hB hB_axis hStar ha hb,
      hB.isSymm.eq c b, gram_y_xy hB hB_axis hStar ha hc,
      ← lemma_4_frobenius_miyamoto_selfAdj hB hb c (miyamoto ha c),
      hB.isSymm.eq (miyamoto hb c) (miyamoto ha c), gram_ac_bc hB hB_axis hStar ha hb hc]
private lemma gram_row5 {j : Fin 9} (h5j : (⟨5, by decide⟩ : Fin 9) ≤ j) :
    B (threeGenBasis ha hb hc ⟨5, by decide⟩) (threeGenBasis ha hb hc j) =
      threeGenGramUpper α β (B a b) (B a c) (B b c) (B a (miyamoto hb c)) ⟨5, by decide⟩ j := by
  fin_cases j <;> try exact absurd h5j (by decide)
  all_goals dsimp [threeGenBasis, threeGenGramUpper]
  · rw [frobenius_miyamoto hB hb c c]; exact gram_self hB_axis hc
  · rw [lemma_4_frobenius_miyamoto_selfAdj hB hb c (miyamoto ha (miyamoto hb c)),
      miyamoto_aba hb ha hc hStar]; simp only [map_add, map_smul, map_sub, smul_eq_mul]
    rw [gram_eps_eq hB_axis (hb.miyamoto ha) c, gram_self hB_axis hc,
      gram_axis_miy hB hc (miyamoto hb a), hB.isSymm.eq c (miyamoto hb a),
      lemma_4_frobenius_miyamoto_selfAdj hB hb a c]
  · rw [frobenius_miyamoto hB hb c (miyamoto ha c)]; exact gram_y_xy hB hB_axis hStar ha hc
  · exact gram_58 hB hB_axis hStar ha hb hc
private lemma gram_row6 {j : Fin 9} (h6j : (⟨6, by decide⟩ : Fin 9) ≤ j) :
    B (threeGenBasis ha hb hc ⟨6, by decide⟩) (threeGenBasis ha hb hc j) =
      threeGenGramUpper α β (B a b) (B a c) (B b c) (B a (miyamoto hb c)) ⟨6, by decide⟩ j := by
  fin_cases j <;> try exact absurd h6j (by decide)
  all_goals dsimp [threeGenBasis, threeGenGramUpper]
  · rw [frobenius_miyamoto hB ha, frobenius_miyamoto hB hb]; exact gram_self hB_axis hc
  · rw [lemma_4_frobenius_miyamoto_selfAdj hB ha (miyamoto hb c) (miyamoto hb (miyamoto ha c)),
      miyamoto_aba ha hb hc hStar]; simp only [map_add, map_smul, map_sub, smul_eq_mul]
    rw [gram_eps_eq hB_axis (ha.miyamoto hb) c, gram_ab_c hB hB_axis hStar ha hb,
      hB.isSymm.eq (miyamoto hb c) c, gram_y_xy hB hB_axis hStar hb hc,
      hB.isSymm.eq (miyamoto hb c) (miyamoto ha b), gram_ab_bc hB hB_axis hStar ha hb,
      gram_58 hB hB_axis hStar ha hb hc]; ring
  · rw [lemma_4_frobenius_miyamoto_selfAdj hB ha (miyamoto hb c) (miyamoto hc (miyamoto ha b)),
      miyamoto_aba ha hc hb hStar]; simp only [map_add, map_smul, map_sub, smul_eq_mul]
    rw [gram_eps_eq hB_axis (ha.miyamoto hc) b, hB.isSymm.eq (miyamoto ha c) b,
      ← lemma_4_frobenius_miyamoto_selfAdj hB ha b c, gram_ab_c hB hB_axis hStar ha hb,
      hB.isSymm.eq (miyamoto hb c) b, gram_axis_miy hB hb c,
      hB.isSymm.eq (miyamoto hb c) (miyamoto ha c), gram_ac_bc hB hB_axis hStar ha hb hc,
      frobenius_miyamoto hB hb c (miyamoto ha c), gram_y_xy hB hB_axis hStar ha hc]; ring
private lemma gram_row7 {j : Fin 9} (h7j : (⟨7, by decide⟩ : Fin 9) ≤ j) :
    B (threeGenBasis ha hb hc ⟨7, by decide⟩) (threeGenBasis ha hb hc j) =
      threeGenGramUpper α β (B a b) (B a c) (B b c) (B a (miyamoto hb c)) ⟨7, by decide⟩ j := by
  fin_cases j <;> try exact absurd h7j (by decide)
  all_goals dsimp [threeGenBasis, threeGenGramUpper]
  · rw [frobenius_miyamoto hB hb, frobenius_miyamoto hB ha]; exact gram_self hB_axis hc
  · have hab : miyamoto ha b = miyamoto hb a + epsScalar α β (B a b) • (b - a) := by
      have h := gram_miy_swap hB_axis hStar ha hb; linear_combination (norm := abel) -h
    rw [lemma_4_frobenius_miyamoto_selfAdj hB hb (miyamoto ha c) (miyamoto hc (miyamoto ha b)),
      hab, map_add, map_smul, map_sub, map_add, map_smul, map_sub, miyamoto_aba hb hc ha hStar,
      gram_miy_self hB hB_axis hStar hc hb, gram_miy_swap hB_axis hStar ha hc]
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    rw [gram_eps_eq hB_axis (hb.miyamoto hc) a, hB.isSymm.eq (miyamoto hb c) a,
      hB.isSymm.eq (miyamoto ha c) a, gram_axis_miy hB ha c,
      frobenius_miyamoto hB ha c (miyamoto hb c), gram_y_xy hB hB_axis hStar hb hc,
      hB.isSymm.eq (miyamoto ha c) b, ← lemma_4_frobenius_miyamoto_selfAdj hB ha b c,
      gram_ab_c hB hB_axis hStar ha hb, hB.isSymm.eq (miyamoto ha c) c,
      gram_y_xy hB hB_axis hStar ha hc, gram_47 hB hB_axis hStar ha hb hc,
      gram_ac_ba hB hB_axis hStar ha hb, gram_ac_bc hB hB_axis hStar ha hb hc,
      hB.isSymm.eq c b]; ring

end GramCore
end GramHelpers

section Prop8Main
variable {K A : Type*} [Field K] [NonUnitalNonAssocCommRing A] [Module K A]
  [SMulCommClass K A A] {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a b c : A}

/-- Symmetry of the Gram matrix in Proposition 8. -/
theorem prop_8_gram_matrix_symm
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw
      ({a, b, c} : Set A))
    (hStar : StarCondition A α β hα1 hβ1 hαβ) (i j : Fin 9) :
    let ha := hAX.isPrimitiveAxis (Set.mem_insert a {b, c})
    let hb := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert b {c}))
    let hc := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl))
    frobeniusForm hAX hStar (threeGenBasis ha hb hc i) (threeGenBasis ha hb hc j) =
      frobeniusForm hAX hStar (threeGenBasis ha hb hc j) (threeGenBasis ha hb hc i) :=
  (frobeniusForm_isFrobeniusForm hAX hStar).isSymm.eq _ _

/-- **Proposition 8 (Complete Exact Gram Matrix)**: Over any field `K` (including `char K = 2`),
for any primitive $\mathcal{J}(\alpha, \beta)$-axial algebra satisfying `StarCondition` and
generated by primitive axes `a, b, c`, every entry of the `9 × 9` Gram matrix of
`frobeniusForm hAX hStar` on `threeGenBasis ha hb hc` equals `threeGenGramEntry α β δ θ γ ω i j`
(matching Table 2 on 43 of 45 upper-triangular entries and repairing `(3, 7)` and `(7, 8)`). -/
theorem prop_8_gram_matrix
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw
      ({a, b, c} : Set A))
    (hStar : StarCondition A α β hα1 hβ1 hαβ) (i j : Fin 9) :
    let ha := hAX.isPrimitiveAxis (Set.mem_insert a {b, c})
    let hb := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert b {c}))
    let hc := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl))
    let B := frobeniusForm hAX hStar
    B (threeGenBasis ha hb hc i) (threeGenBasis ha hb hc j) =
      threeGenGramEntry α β (B a b) (B a c) (B b c) (B a (miyamoto hb c)) i j := by
  dsimp only
  set ha := hAX.isPrimitiveAxis (Set.mem_insert a {b, c})
  set hb := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert b {c}))
  set hc := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl))
  have hB := frobeniusForm_isFrobeniusForm hAX hStar
  have hB_axis := fun ⦃x : A⦄ hx y ↦ frobeniusForm_apply_axis hAX hStar (a := x) hx y
  have hupper : ∀ p q : Fin 9, p ≤ q →
      frobeniusForm hAX hStar (threeGenBasis ha hb hc p) (threeGenBasis ha hb hc q) =
        threeGenGramUpper α β (frobeniusForm hAX hStar a b) (frobeniusForm hAX hStar a c)
          (frobeniusForm hAX hStar b c) (frobeniusForm hAX hStar a (miyamoto hb c)) p q := by
    intro p q hpq; fin_cases p
    · exact gram_row0 hB hB_axis hStar ha hb hc q
    · exact gram_row1 hB hB_axis hStar ha hb hc hpq
    · exact gram_row2 hB hB_axis hStar ha hb hc hpq
    · exact gram_row3 hB hB_axis hStar ha hb hc hpq
    · exact gram_row4 hB hB_axis hStar ha hb hc hpq
    · exact gram_row5 hB hB_axis hStar ha hb hc hpq
    · exact gram_row6 hB hB_axis hStar ha hb hc hpq
    · exact gram_row7 hB hB_axis hStar ha hb hc hpq
    · fin_cases q <;> try exact absurd hpq (by decide)
      dsimp [threeGenBasis, threeGenGramUpper]
      rw [frobenius_miyamoto hB hc, frobenius_miyamoto hB ha]; exact gram_self hB_axis hb
  by_cases hij : i ≤ j
  · rw [threeGenGramEntry_of_le _ _ _ _ _ _ hij]; exact hupper i j hij
  · rw [hB.isSymm.eq, threeGenGramEntry_symm,
    threeGenGramEntry_of_le _ _ _ _ _ _ (le_of_not_ge hij)]
    exact hupper j i (le_of_not_ge hij)

/-- **Proposition 8 — Repaired `(3, 7)` entry `([a]b, [b, a]c)`** stated directly in the paper's
`epsCoeff` and Frobenius-form notation (fixing the sign on `ε_{a,b}^2`). -/
theorem prop_8_gram_entry_ab_bac
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw
      ({a, b, c} : Set A))
    (hStar : StarCondition A α β hα1 hβ1 hαβ) :
    let ha := hAX.isPrimitiveAxis (Set.mem_insert a {b, c})
    let hb := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert b {c}))
    let B := frobeniusForm hAX hStar
    let θ := B a c; let γ := B b c; let ω := B a (miyamoto hb c); let eab := epsCoeff ha b
    B (miyamoto ha b) (miyamoto hb (miyamoto ha c)) =
      θ + eab * (ω - eab * (θ - γ)) - eab * (eab * θ + γ) + eab ^ 2 * (ω - eab * (θ - γ)) := by
  dsimp only
  have h37 := prop_8_gram_matrix hAX hStar ⟨3, by decide⟩ ⟨7, by decide⟩
  dsimp only at h37; rw [threeGenGramEntry_of_le _ _ _ _ _ _ (by decide)] at h37
  rw [gram_eps_eq (fun _ hx y ↦ frobeniusForm_apply_axis hAX hStar hx y) _ b]; exact h37

/-- **Proposition 8 — Repaired `(7, 8)` entry `([b, a]c, [c, a]b)`** stated directly in the
paper's self-referential `epsCoeff` and Frobenius-form notation. -/
theorem prop_8_gram_entry_bac_cab
    (hAX : IsPrimitiveAxialAlgebra K (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw
      ({a, b, c} : Set A))
    (hStar : StarCondition A α β hα1 hβ1 hαβ) :
    let ha := hAX.isPrimitiveAxis (Set.mem_insert a {b, c})
    let hb := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert b {c}))
    let hc := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl))
    let B := frobeniusForm hAX hStar
    let θ := B a c; let γ := B b c; let ω := B a (miyamoto hb c)
    let eab := epsCoeff ha b; let eac := epsCoeff ha c; let ebc := epsCoeff hb c
    let etbc_a := epsCoeff (hb.miyamoto hc) a
    B (miyamoto hb (miyamoto ha c)) (miyamoto hc (miyamoto ha b)) =
      etbc_a * (θ - B (miyamoto ha c) (miyamoto hb c)) + γ - ebc * (γ - 1) +
        eab * (ebc * (ω - eab * (θ - γ) - B (miyamoto ha c) (miyamoto hb c)) +
          θ - eac * (θ - 1) - B (miyamoto hb (miyamoto ha c)) (miyamoto ha c) -
          eac * (B (miyamoto ha c) (miyamoto hb a) - B (miyamoto ha c) (miyamoto hb c))) := by
  dsimp only
  set ha := hAX.isPrimitiveAxis (Set.mem_insert a {b, c})
  set hb := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert b {c}))
  set hc := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl))
  have hB := frobeniusForm_isFrobeniusForm hAX hStar
  have hB_axis := fun ⦃x : A⦄ hx y ↦ frobeniusForm_apply_axis hAX hStar (a := x) hx y
  have h78 := prop_8_gram_matrix hAX hStar ⟨7, by decide⟩ ⟨8, by decide⟩
  dsimp only at h78; rw [threeGenGramEntry_of_le _ _ _ _ _ _ (by decide)] at h78
  rw [hB.isSymm.eq (miyamoto hb (miyamoto ha c)) (miyamoto ha c), gram_eps_eq hB_axis ha b,
    gram_eps_eq hB_axis ha c, gram_eps_eq hB_axis hb c, gram_eps_eq hB_axis (hb.miyamoto hc) a,
    hB.isSymm.eq (miyamoto hb c) a, gram_ac_ba hB hB_axis hStar ha hb,
    gram_ac_bc hB hB_axis hStar ha hb hc, gram_47 hB hB_axis hStar ha hb hc]; exact h78

end Prop8Main
end Proposition8

section DisproofsAndWitness

private lemma miyamoto_eq_id_of_eigenspace_beta_bot {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {α β : K} {hα1 : α ≠ 1} {hβ1 : β ≠ 1} {hαβ : α ≠ β} {a : A}
    (ha : IsPrimitiveAxis (JFusion α β hα1 hβ1 hαβ).toFusionLaw a)
    (hβbot : eigenspace K a β = ⊥) (x : A) : miyamoto ha x = x := by
  have hneg : negSubspace (JFusion α β hα1 hβ1 hαβ) a = ⊥ := by
    rw [negSubspace_def, threeEigenFusionLaw_neg, eigenspaceSum_singleton, hβbot]
  exact miyamoto_apply_of_mem_posSubspace ha
    ((by simpa only [hneg, sup_bot_eq] using posSubspace_sup_negSubspace ha :
      posSubspace (JFusion α β hα1 hβ1 hαβ) a = ⊤) ▸ Submodule.mem_top)

private lemma twoDimHalf_c_primitive :
    IsPrimitiveAxis (JFusion (1 / 2 : ℚ) 3 (by norm_num) (by norm_num) (by norm_num)).toFusionLaw
      (⟨1 / 2, 1 / 2⟩ : TwoDimAlphaAlg ℚ (1 / 2) 3) := by
  set c : TwoDimAlphaAlg ℚ (1 / 2) 3 := ⟨1 / 2, 1 / 2⟩
  set v : TwoDimAlphaAlg ℚ (1 / 2) 3 := ⟨1, -1⟩
  have hc_sq : c * c = c := by ext <;> simp [c] <;> norm_num
  have hv_mem : v ∈ eigenspace ℚ c (1 / 2 : ℚ) := by rw [mem_eigenspace_iff]; ext <;> simp [c, v]
  have hdec : ∀ x : TwoDimAlphaAlg ℚ (1 / 2) 3,
      x = (x.c0 + x.c1) • c + ((1 / 2 : ℚ) * (x.c0 - x.c1)) • v := fun x ↦ by
    ext <;> simp [c, v] <;> ring
  have hall : ∀ (μ : ℚ) {x : TwoDimAlphaAlg ℚ (1 / 2) 3}, x ∈ eigenspace ℚ c μ →
      (1 - μ) * (x.c0 + x.c1) = 0 ∧ (1 / 2 - μ) * (x.c0 - x.c1) = 0 := fun μ x hx ↦ by
    have hm := (mem_eigenspace_iff ℚ).mp hx
    have h0 := congrArg TwoDimAlphaAlg.c0 hm; have h1 := congrArg TwoDimAlphaAlg.c1 hm
    simp only [TwoDimAlphaAlg.mul_c0, TwoDimAlphaAlg.mul_c1, TwoDimAlphaAlg.smul_c0,
      TwoDimAlphaAlg.smul_c1, smul_eq_mul, c] at h0 h1
    exact ⟨by linear_combination h0 + h1, by linear_combination h0 - h1⟩
  refine isPrimitiveAxis_of_twoDim_decomp (η := (1 / 2 : ℚ)) (θ := (3 : ℚ)) (by simp)
    (fun h ↦ by have h0 := congrArg TwoDimAlphaAlg.c0 h; simp [c] at h0) hc_sq
    (le_antisymm (fun x hx ↦ by
      rw [hdec x, show x.c0 - x.c1 = 0 by have := (hall 1 hx).2; linarith]
      simpa using Submodule.mem_span_singleton.mpr ⟨x.c0 + x.c1, rfl⟩) (fun _ hx ↦ by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact Submodule.smul_mem _ r (by rw [mem_eigenspace_iff, hc_sq, one_smul])))
    (le_antisymm (fun x hx ↦ by
      rw [hdec x, show x.c0 + x.c1 = 0 by have := (hall (1 / 2) hx).1; linarith]
      simpa using Submodule.mem_span_singleton.mpr ⟨(1 / 2 : ℚ) * (x.c0 - x.c1), rfl⟩)
      (fun _ hx ↦ by
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx; exact Submodule.smul_mem _ s hv_mem))
    (eq_bot_iff.mpr fun x hx ↦ by
      rw [hdec x, show x.c0 + x.c1 = 0 by have := (hall 3 hx).1; linarith,
        show x.c0 - x.c1 = 0 by have := (hall 3 hx).2; linarith]; simp)
    (eq_top_iff.mpr fun x _ ↦ by
      rw [hdec x]; exact Submodule.add_mem _
        (mem_eigenspaceSum_of_mem ℚ (μ := 1) (by simp)
          (Submodule.smul_mem _ _ (by rw [mem_eigenspace_iff, hc_sq, one_smul])))
        (mem_eigenspaceSum_of_mem ℚ (μ := (1 / 2 : ℚ)) (by simp) (Submodule.smul_mem _ _ hv_mem)))
    (by simp) (by simp) (by simp)
    (by rw [show v * v = 0 by ext <;> simp [v] <;> norm_num]; exact Submodule.zero_mem _)
    (fun μ hμ ↦ by simpa [threeEigenFusionLaw_carrier] using hμ)

/-- **Disproof of the literal printed Table 2 `(3, 7)` entry `([a]b, [b, a]c)`**:
On `TwoDimAlphaAlg ℚ (1 / 2) 3` with primitive axes `a = axisA`, `b = axisB`, `c = ⟨1/2, 1/2⟩`,
`B ([a]b) ([b, a]c) = 1` whereas the printed Table 2 formula evaluates to `-1`. -/
theorem prop_8_table2_ab_bac_literal_false :
    let α : ℚ := 1 / 2; let β : ℚ := 3
    let hα1 : α ≠ 1 := by norm_num
    let hβ1 : β ≠ 1 := by norm_num
    let hαβ : α ≠ β := by norm_num
    let a : TwoDimAlphaAlg ℚ α β := TwoDimAlphaAlg.axisA
    let b : TwoDimAlphaAlg ℚ α β := TwoDimAlphaAlg.axisB
    let c : TwoDimAlphaAlg ℚ α β := ⟨1 / 2, 1 / 2⟩
    ∃ (hAX : IsPrimitiveAxialAlgebra ℚ (threeEigenFusionLaw α β hα1 hβ1 hαβ).toFusionLaw
        ({a, b, c} : Set (TwoDimAlphaAlg ℚ α β)))
      (hStar : StarCondition (TwoDimAlphaAlg ℚ α β) α β hα1 hβ1 hαβ),
      let ha := hAX.isPrimitiveAxis (Set.mem_insert a {b, c})
      let hb := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert b {c}))
      let B := frobeniusForm hAX hStar
      let θ := B a c; let γ := B b c; let ω := B a (miyamoto hb c); let eab := epsCoeff ha b
      B (miyamoto ha b) (miyamoto hb (miyamoto ha c)) = 1 ∧
      θ + eab * (ω - eab * (θ - γ)) - eab * (eab * θ + γ) -
        eab ^ 2 * (ω - eab * (θ - γ)) = -1 ∧
      B (miyamoto ha b) (miyamoto hb (miyamoto ha c)) ≠
        θ + eab * (ω - eab * (θ - γ)) - eab * (eab * θ + γ) -
          eab ^ 2 * (ω - eab * (θ - γ)) := by
  dsimp only
  have hα1 : (1 / 2 : ℚ) ≠ 1 := by norm_num
  have hβ1 : (3 : ℚ) ≠ 1 := by norm_num
  have hαβ : (1 / 2 : ℚ) ≠ 3 := by norm_num
  set a : TwoDimAlphaAlg ℚ (1 / 2) 3 := TwoDimAlphaAlg.axisA
  set b : TwoDimAlphaAlg ℚ (1 / 2) 3 := TwoDimAlphaAlg.axisB
  set c : TwoDimAlphaAlg ℚ (1 / 2) 3 := ⟨1 / 2, 1 / 2⟩
  have hAX : IsPrimitiveAxialAlgebra ℚ (JFusion (1 / 2 : ℚ) 3 hα1 hβ1 hαβ).toFusionLaw
      ({a, b, c} : Set (TwoDimAlphaAlg ℚ (1 / 2) 3)) :=
    isPrimitiveAxialAlgebra_iff.mpr ⟨by
      rintro x (rfl | rfl | rfl)
      · exact TwoDimAlphaAlg.isPrimitiveAxis_axisA hα1 hβ1 hαβ
      · exact TwoDimAlphaAlg.isPrimitiveAxis_axisB hα1 hβ1 hαβ
      · exact twoDimHalf_c_primitive, eq_top_iff.mpr <| by
      rw [← (TwoDimAlphaAlg.isPrimitiveAxialAlgebra (K := ℚ) hα1 hβ1 hαβ).adjoin_eq_top]
      exact NonUnitalAlgebra.adjoin_mono fun x hx ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl <;> tauto⟩
  have hStar : StarCondition (TwoDimAlphaAlg ℚ (1 / 2) 3) (1 / 2) 3 hα1 hβ1 hαβ :=
    (TwoDimAlphaAlg.twoDimAlphaAlg_starCondition_iff hα1 hβ1 hαβ).mpr (by norm_num)
  refine ⟨hAX, hStar, ?_⟩
  have ha_β : eigenspace ℚ a (3 : ℚ) = ⊥ := (TwoDimAlphaAlg.axisA_eigenspaces hα1 hβ1 hαβ).2.2.1
  have hb_β : eigenspace ℚ b (3 : ℚ) = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    have hm := (mem_eigenspace_iff ℚ).mp hx
    have h0 := congrArg TwoDimAlphaAlg.c0 hm; have h1 := congrArg TwoDimAlphaAlg.c1 hm
    simp only [TwoDimAlphaAlg.mul_c0, TwoDimAlphaAlg.mul_c1, TwoDimAlphaAlg.smul_c0,
      TwoDimAlphaAlg.smul_c1, b, TwoDimAlphaAlg.axisB_c0, TwoDimAlphaAlg.axisB_c1,
      smul_eq_mul] at h0 h1; ext <;> simp <;> linarith
  have hmiy_a : ∀ (h : IsPrimitiveAxis (JFusion (1 / 2 : ℚ) 3 hα1 hβ1 hαβ).toFusionLaw a) y,
      miyamoto h y = y := fun h ↦ miyamoto_eq_id_of_eigenspace_beta_bot h ha_β
  have hmiy_b : ∀ (h : IsPrimitiveAxis (JFusion (1 / 2 : ℚ) 3 hα1 hβ1 hαβ).toFusionLaw b) y,
      miyamoto h y = y := fun h ↦ miyamoto_eq_id_of_eigenspace_beta_bot h hb_β
  set Fsum : LinearMap.BilinForm ℚ (TwoDimAlphaAlg ℚ (1 / 2) 3) :=
    LinearMap.mk₂ ℚ (fun x y ↦ (x.c0 + x.c1) * (y.c0 + y.c1)) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  have hB_eq : frobeniusForm hAX hStar = Fsum :=
    frobeniusForm_unique_of_span_axes hAX (frobeniusForm_isFrobeniusForm _ _)
      (isFrobeniusForm_iff.mpr ⟨⟨fun _ _ ↦ by simp [Fsum]; ring⟩,
        fun _ _ _ ↦ by simp [Fsum]; ring⟩) fun x hx ↦ by
        rw [frobeniusForm_self hAX hStar (hAX.isPrimitiveAxis hx)]
        rcases hx with rfl | rfl | rfl <;> simp [Fsum, a, b, c]; norm_num
  have heab : epsCoeff (hAX.isPrimitiveAxis (Set.mem_insert a {b, c})) b = 1 := by
    rw [epsCoeff_apply, ← frobeniusForm_apply_axis hAX hStar _ b, hB_eq]
    simp [Fsum, a, b]; norm_num
  simp only [hmiy_a, hmiy_b, heab, hB_eq, Fsum, LinearMap.mk₂_apply, a, b, c,
    TwoDimAlphaAlg.axisA_c0, TwoDimAlphaAlg.axisA_c1, TwoDimAlphaAlg.axisB_c0,
    TwoDimAlphaAlg.axisB_c1]; norm_num
private lemma miyamoto_threeEigen_of_jordan {K A : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]
    {η : K} {hη0 : η ≠ 0} {hη1 : η ≠ 1} {a : A}
    (ha : IsPrimitiveAxis (jordanFusionLaw η hη0 hη1).toFusionLaw a) (x : A) :
    miyamoto (isPrimitiveAxis_threeEigen_of_jordan ha) x = miyamoto ha x := by
  obtain ⟨u, v, rfl, -⟩ :=
    Submodule.existsUnique_add_of_isCompl (isCompl_posSubspace_negSubspace ha) x
  have hpos : posSubspace (threeEigenFusionLaw (0 : K) η zero_ne_one hη1 hη0.symm) a =
      posSubspace (jordanFusionLaw η hη0 hη1) a := by
    rw [posSubspace_def, posSubspace_def, threeEigenFusionLaw_pos, jordanFusionLaw_pos]
  have hneg : negSubspace (threeEigenFusionLaw (0 : K) η zero_ne_one hη1 hη0.symm) a =
      negSubspace (jordanFusionLaw η hη0 hη1) a := by
    rw [negSubspace_def, negSubspace_def, threeEigenFusionLaw_neg, jordanFusionLaw_neg]
  rw [map_add, map_add,
    miyamoto_apply_of_mem_posSubspace (isPrimitiveAxis_threeEigen_of_jordan ha) (hpos.symm ▸ u.2),
    miyamoto_apply_of_mem_negSubspace (isPrimitiveAxis_threeEigen_of_jordan ha) (hneg.symm ▸ v.2),
    miyamoto_apply_of_mem_posSubspace ha u.2, miyamoto_apply_of_mem_negSubspace ha v.2]
private lemma matsuo_neg_one_idempotent_mem {d : Matsuo3C ℚ (-1)} (hd0 : d ≠ 0)
    (hdsq : d * d = d) : d = Matsuo3C.a0 ∨ d = Matsuo3C.a1 ∨ d = Matsuo3C.a2 := by
  have h0 := congrArg Matsuo3C.c0 hdsq; have h1 := congrArg Matsuo3C.c1 hdsq
  have h2 := congrArg Matsuo3C.c2 hdsq
  simp only [Matsuo3C.mul_c0, Matsuo3C.mul_c1, Matsuo3C.mul_c2] at h0 h1 h2
  have e0 : (d.c0 - d.c1) * (d.c0 - d.c2) = d.c0 := by linear_combination h0
  have e1 : (d.c1 - d.c0) * (d.c1 - d.c2) = d.c1 := by linear_combination h1
  have e2 : (d.c2 - d.c0) * (d.c2 - d.c1) = d.c2 := by linear_combination h2
  have h01 : ∀ {r : ℚ}, r * r = r → r = 0 ∨ r = 1 := fun {r} h ↦
    (mul_eq_zero.mp (by linear_combination h : r * (r - 1) = 0)).imp id sub_eq_zero.mp
  have hpair : d.c0 = d.c1 ∨ d.c1 = d.c2 ∨ d.c0 = d.c2 := by
    by_contra! ⟨h01, h12, h02⟩
    have s01 : d.c0 + d.c1 - 2 * d.c2 = 1 :=
      mul_left_cancel₀ (sub_ne_zero.mpr h01) (by linear_combination e0 - e1)
    have s12 : d.c1 + d.c2 - 2 * d.c0 = 1 :=
      mul_left_cancel₀ (sub_ne_zero.mpr h12) (by linear_combination e1 - e2)
    exact h02 (by linarith)
  rcases hpair with h | h | h
  · have c0 : d.c0 = 0 := by rw [h, sub_self, zero_mul] at e0; exact h.trans e0.symm
    have c1 : d.c1 = 0 := h.symm.trans c0
    rcases h01 (by rw [c0, c1, sub_zero] at e2; exact e2) with c2 | c2
    · exact absurd (by ext <;> simp [c0, c1, c2]) hd0
    · exact Or.inr (Or.inr (by ext <;> simp [c0, c1, c2]))
  · have c1 : d.c1 = 0 := by rw [h, sub_self, mul_zero] at e1; exact h.trans e1.symm
    have c2 : d.c2 = 0 := h.symm.trans c1
    rcases h01 (by rw [c1, c2, sub_zero] at e0; exact e0) with c0 | c0
    · exact absurd (by ext <;> simp [c0, c1, c2]) hd0
    · exact Or.inl (by ext <;> simp [c0, c1, c2])
  · have c0 : d.c0 = 0 := by rw [h, sub_self, mul_zero] at e0; exact h.trans e0.symm
    have c2 : d.c2 = 0 := h.symm.trans c0
    rcases h01 (by rw [c0, c2, sub_zero] at e1; exact e1) with c1 | c1
    · exact absurd (by ext <;> simp [c0, c1, c2]) hd0
    · exact Or.inr (Or.inl (by ext <;> simp [c0, c1, c2]))
private lemma matsuo_neg_one_setup :
    IsPrimitiveAxialAlgebra ℚ
      (threeEigenFusionLaw (0 : ℚ) (-1) (by norm_num) (by norm_num) (by norm_num)).toFusionLaw
      ({Matsuo3C.a0, Matsuo3C.a1, Matsuo3C.a2} : Set (Matsuo3C ℚ (-1))) ∧
    StarCondition (Matsuo3C ℚ (-1)) (0 : ℚ) (-1) (by norm_num) (by norm_num) (by norm_num) := by
  have hm0 : (-1 : ℚ) ≠ 0 := by norm_num
  have hm1 : (-1 : ℚ) ≠ 1 := by norm_num
  have hJ := Matsuo3C.isPrimitiveAxialAlgebra (K := ℚ) hm0 hm1
  refine ⟨isPrimitiveAxialAlgebra_iff.mpr
      ⟨fun _ hx ↦ isPrimitiveAxis_threeEigen_of_jordan (hJ.isPrimitiveAxis hx), hJ.adjoin_eq_top⟩,
    (starCondition_iff _ _ _ _ _ _).mpr fun d e hd he ↦ ?_⟩
  have hF := Matsuo3C.isFrobeniusForm_frobeniusForm (K := ℚ) (η := -1)
  have hself : ∀ ⦃x : Matsuo3C ℚ (-1)⦄,
      IsPrimitiveAxis (JFusion (0 : ℚ) (-1) zero_ne_one hm1 hm0.symm).toFusionLaw x →
      Matsuo3C.frobeniusForm x x = 1 := fun _ hx ↦ by
    rcases matsuo_neg_one_idempotent_mem hx.ne_zero hx.mul_self with rfl | rfl | rfl <;>
      simp [Matsuo3C.frobeniusForm_apply]
  have hde := frobenius_axis_apply hF hd e; have hed := frobenius_axis_apply hF he d
  rw [hself hd, mul_one] at hde; rw [hself he, mul_one] at hed; rw [← hde, ← hed, hF.isSymm.eq]

/-- **Disproof of the literal printed Table 2 `(7, 8)` entry `([b, a]c, [c, a]b)`**:
On `Matsuo3C ℚ (-1)` with primitive axes `a = a0`, `b = a1`, `c = a2`,
`B ([b, a]c) ([c, a]b) = -1 / 2` whereas the printed Table 2 formula evaluates to `-2`. -/
theorem prop_8_table2_bac_cab_literal_false :
    let h01 : (0 : ℚ) ≠ 1 := by norm_num
    let hm1 : (-1 : ℚ) ≠ 1 := by norm_num
    let h0m : (0 : ℚ) ≠ -1 := by norm_num
    let a : Matsuo3C ℚ (-1) := Matsuo3C.a0; let b : Matsuo3C ℚ (-1) := Matsuo3C.a1
    let c : Matsuo3C ℚ (-1) := Matsuo3C.a2
    ∃ (hAX : IsPrimitiveAxialAlgebra ℚ (threeEigenFusionLaw (0 : ℚ) (-1) h01 hm1 h0m).toFusionLaw
        ({a, b, c} : Set (Matsuo3C ℚ (-1))))
      (hStar : StarCondition (Matsuo3C ℚ (-1)) 0 (-1) h01 hm1 h0m),
      let ha := hAX.isPrimitiveAxis (Set.mem_insert a {b, c})
      let hb := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert b {c}))
      let hc := hAX.isPrimitiveAxis (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl))
      let B := frobeniusForm hAX hStar
      let θ := B a c; let γ := B b c; let ω := B a (miyamoto hb c)
      let eab := epsCoeff ha b; let eac := epsCoeff ha c; let ebc := epsCoeff hb c
      let etbc_a := epsCoeff (hb.miyamoto hc) a
      let printed :=
        etbc_a * (θ - B (miyamoto ha c) (miyamoto hb c)) + γ - ebc * (γ - 1) +
          eab * ebc * (ω - eab * (θ - γ) - B (miyamoto ha c) (miyamoto hb c)) +
          θ - eac * (θ - 1) - B (miyamoto hb (miyamoto ha c)) (miyamoto ha c) -
          eac * (B (miyamoto ha c) c - θ)
      B (miyamoto hb (miyamoto ha c)) (miyamoto hc (miyamoto ha b)) = -1 / 2 ∧
      printed = -2 ∧
      B (miyamoto hb (miyamoto ha c)) (miyamoto hc (miyamoto ha b)) ≠ printed := by
  obtain ⟨hAX, hStar⟩ := matsuo_neg_one_setup; refine ⟨hAX, hStar, ?_⟩; dsimp only
  have hm0 : (-1 : ℚ) ≠ 0 := by norm_num
  have hm1 : (-1 : ℚ) ≠ 1 := by norm_num
  set ha := hAX.isPrimitiveAxis (Set.mem_insert Matsuo3C.a0 {Matsuo3C.a1, Matsuo3C.a2})
  set hb := hAX.isPrimitiveAxis (Set.mem_insert_of_mem _ (Set.mem_insert Matsuo3C.a1 {Matsuo3C.a2}))
  set hc := hAX.isPrimitiveAxis (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hB_eq : frobeniusForm hAX hStar = Matsuo3C.frobeniusForm :=
    frobeniusForm_unique_of_span_axes hAX (frobeniusForm_isFrobeniusForm _ _)
      Matsuo3C.isFrobeniusForm_frobeniusForm fun x hx ↦ by
        rw [frobeniusForm_self hAX hStar (hAX.isPrimitiveAxis hx)]
        rcases hx with rfl | rfl | rfl <;> simp [Matsuo3C.frobeniusForm_apply]
  have heps : ∀ {x : Matsuo3C ℚ (-1)} (hx : IsPrimitiveAxis _ x) (y : Matsuo3C ℚ (-1)),
      epsCoeff hx y = 2 * Matsuo3C.frobeniusForm x y + 1 := fun hx y ↦ by
    rw [epsCoeff_apply, ← frobeniusForm_apply_axis hAX hStar hx, hB_eq]; ring
  rw [heps (hb.miyamoto hc), heps ha, heps ha, heps hb,
    (miyamoto_threeEigen_of_jordan (Matsuo3C.isPrimitiveAxis_a0 hm0 hm1) _).trans
      (Matsuo3C.miyamoto_a0_a1 hm0 hm1),
    (miyamoto_threeEigen_of_jordan (Matsuo3C.isPrimitiveAxis_a0 hm0 hm1) _).trans
      (Matsuo3C.miyamoto_a0_a2 hm0 hm1),
    (miyamoto_threeEigen_of_jordan (Matsuo3C.isPrimitiveAxis_a1 hm0 hm1) _).trans
      (Matsuo3C.miyamoto_a1_a2 hm0 hm1),
    miyamoto_self hb (by simp), miyamoto_self hc (by simp), hB_eq]
  simp [Matsuo3C.frobeniusForm_apply]; norm_num

/-- **Non-vacuity witness for Proposition 8**: `Matsuo3C ℚ (-1)` is a genuine 3-dimensional
primitive $\mathcal{J}(0, -1)$-axial algebra generated by three distinct primitive axes
`a0, a1, a2` and satisfying `StarCondition`. -/
theorem prop_8_witness :
    IsPrimitiveAxialAlgebra ℚ
      (threeEigenFusionLaw (0 : ℚ) (-1) (by norm_num) (by norm_num) (by norm_num)).toFusionLaw
      ({Matsuo3C.a0, Matsuo3C.a1, Matsuo3C.a2} : Set (Matsuo3C ℚ (-1))) ∧
    StarCondition (Matsuo3C ℚ (-1)) (0 : ℚ) (-1) (by norm_num) (by norm_num) (by norm_num) ∧
    Module.finrank ℚ (Matsuo3C ℚ (-1)) = 3 ∧
    (Matsuo3C.a0 : Matsuo3C ℚ (-1)) ≠ Matsuo3C.a1 ∧
    (Matsuo3C.a0 : Matsuo3C ℚ (-1)) ≠ Matsuo3C.a2 ∧
    (Matsuo3C.a1 : Matsuo3C ℚ (-1)) ≠ Matsuo3C.a2 := by
  obtain ⟨hAX, hStar⟩ := matsuo_neg_one_setup
  refine ⟨hAX, hStar,
    by simpa using Module.finrank_eq_card_basis (Matsuo3C.stdBasis (K := ℚ) (η := -1)),
    fun h ↦ by have h0 := congrArg Matsuo3C.c0 h; simp at h0,
    fun h ↦ by have h0 := congrArg Matsuo3C.c0 h; simp at h0,
    fun h ↦ by have h1 := congrArg Matsuo3C.c1 h; simp at h1⟩

end DisproofsAndWitness

end Papers.arxiv_2410_02034
