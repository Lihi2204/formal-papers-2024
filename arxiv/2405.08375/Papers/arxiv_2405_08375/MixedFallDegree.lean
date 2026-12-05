module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Corbo Esposito, Rosa Fera,
   Francesco Romeo, "OliVier: an Oil and Vinegar based cryptosystem", arXiv:2405.08375v1,
   https://arxiv.org/abs/2405.08375v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08375/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2405_08375.FirstFallDegree
public import Papers.arxiv_2405_08375.PolarAnalysis

/-!
# Inclusion-Exclusion Fall-Degree Formulas, Syzygy Bounds, and Parameter Verification

This module formalizes the inclusion-exclusion defect formulas `σ^d_i` and `σ̃^d_i`, syzygy-quotient
dimension lower bounds, Examples 3.1 and 3.2 (Tables 1 and 2), and the Section 7 `d_fall` parameter
verification (Table 3) of Corbo Esposito, Fera, and Romeo (`arXiv:2405.08375v1`).

## Main declarations

* `Papers.arxiv_2405_08375.sigmaOVLiteral`, `sigmaOV`, `mixedTermA`, `mixedTermB`, `sigmaMixed`,
  `predictedMixedFallDegree`.
* `Papers.arxiv_2405_08375.finrank_syzygyQuotient_three_ge_neg_sigmaOV`,
  `finrank_syzygyQuotient_four_one_ge_neg_sigmaOV`,
  `finrank_syzygyQuotient_mixed_four_one_ge`, `exists_linearIndependent_oilOilProj`.
* `Papers.arxiv_2405_08375.sigmaOVLiteral_discrepancy_example_3_1`, `example_3_1_verification`,
  `example_3_2_verification`, `predictedMixedFallDegree_olivierProposed`.

## Formalization Notes

* In `main.tex:485, 489`, the printed binomial factor `binom(e + j, j)` in `σ^d_i` omits `+ 1` in
  the lower index (`binom(e + j, j + 1)`): `sigmaOVLiteral 20 9 25 4 1 = 2921 ≠ -20`, whereas
  `sigmaOV 20 9 25 4 1 = -20` reproduces every entry of Tables 1, 2, and 3.
* In `main.tex:575`, the mixed cross-term `B_j` ranges over genuinely mixed pairs `h ≥ 1, k ≥ 1`
  with `h + k = j` (pure `k = 0` is `A_j` and pure `h = 0` is already counted in `σ^d_i`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08375

private instance instModuleFiniteGradedFieldQuotientZMod2 {n : ℕ} :
    Module.Finite (ZMod 2) (GradedFieldQuotient (ZMod 2) 2 n) :=
  Module.Finite.equiv (sqfreeEquiv (ZMod 2) n).symm

private lemma sqfree_char2_neg' {n : ℕ} (x : GradedFieldQuotient (ZMod 2) 2 n) : -x = x := by
  have h1 : (-1 : ZMod 2) = 1 := by decide
  calc -x = (-1 : ZMod 2) • x := (neg_one_smul (ZMod 2) x).symm
    _ = (1 : ZMod 2) • x := by rw [h1]
    _ = x := one_smul _ x

/-! ### Inclusion-exclusion defect formulas `σ^d_i` and `σ̃^d_i` (`main.tex:485-577`) -/

section DefectFormulas

/-- Literal printed expression `η^{i+1}_d - ∑_{j=0}^i (-1)^j η^{i-j}_{d-2j-2} binom(e + j, j)`
from `main.tex:489`, which omits `+ 1` in the lower index of `binom(e + j, j + 1)`. -/
def sigmaOVLiteral (n v e d i : ℕ) : ℤ :=
  (etaCount n v d (i + 1) : ℤ) -
    ∑ j ∈ Finset.range (i + 1),
      if 2 * j + 2 ≤ d then
        (-1 : ℤ) ^ j * (etaCount n v (d - 2 * j - 2) (i - j) : ℤ) * ((e + j).choose j : ℤ)
      else 0

/-- Repaired Oil-and-Vinegar defect formula
`σ^d_i = η^{i+1}_d - ∑_{j=0}^i (-1)^j η^{i-j}_{d-2j-2} binom(e + j, j + 1)` (`main.tex:489`). -/
def sigmaOV (n v e d i : ℕ) : ℤ :=
  (etaCount n v d (i + 1) : ℤ) -
    ∑ j ∈ Finset.range (i + 1),
      if 2 * j + 2 ≤ d then
        (-1 : ℤ) ^ j * (etaCount n v (d - 2 * j - 2) (i - j) : ℤ) * ((e + j).choose (j + 1) : ℤ)
      else 0

/-- Pure fully-quadratic contribution `A_j = η^{i+1-2j}_{d-2j} binom(u + j - 1, j)` when
`2j ≤ d` and `2j ≤ i + 1` (`main.tex:567-570`, indexed for `j ≥ 1`). -/
def mixedTermA (n v u d i j : ℕ) : ℤ :=
  if 2 * j ≤ d ∧ 2 * j ≤ i + 1 then
    (etaCount n v (d - 2 * j) (i + 1 - 2 * j) : ℤ) * ((u + j - 1).choose j : ℤ)
  else 0

/-- Cross-product contribution `B_j = ∑_{h ≥ 1, k ≥ 1, h + k = j} η^{i+1-2h-k}_{d-2j}
binom(u + h - 1, h) binom(e + k - 1, k)` (`main.tex:574-576`). -/
def mixedTermB (n v e u d i j : ℕ) : ℤ :=
  ∑ h_pred ∈ Finset.range (j - 1),
    let h := h_pred + 1
    let k := j - h
    if 2 * j ≤ d ∧ 2 * h + k ≤ i + 1 then
      (etaCount n v (d - 2 * j) (i + 1 - 2 * h - k) : ℤ) *
        ((u + h - 1).choose h : ℤ) * ((e + k - 1).choose k : ℤ)
    else 0

/-- Mixed OV + fully-quadratic defect formula
`σ̃^d_i = σ^d_i + ∑_{j=1}^i (-1)^j (A_j + B_j)` (`main.tex:563`). -/
def sigmaMixed (n v e u d i : ℕ) : ℤ :=
  sigmaOV n v e d i +
    ∑ j_pred ∈ Finset.range i,
      let j := j_pred + 1
      (-1 : ℤ) ^ j * (mixedTermA n v u d i j + mixedTermB n v e u d i j)

/-- Predicted first fall degree `min { d ≥ 3 | ∃ i ≤ d - 2, σ̃^d_i < 0 }` for a mixed system
(`main.tex:563, 949`). -/
def predictedMixedFallDegree (n v e u : ℕ) : ℕ :=
  sInf { d : ℕ | 3 ≤ d ∧ ∃ i ≤ d - 2, sigmaMixed n v e u d i < 0 }

/-! ### Genuine syzygy-quotient dimension lower bounds over `S₂` (`main.tex:489-491, 548`) -/

/-- Unconditional degree-3 syzygy-quotient lower bound: for every homogeneous OV system `f` of `e`
equations in `n` variables with `v ≤ n` vinegar variables and every `i ∈ ℕ`,
`dim_{𝔽₂}(Syz(f)_3 / T(f)_3) ≥ - sigmaOV n v e 3 i`. -/
theorem finrank_syzygyQuotient_three_ge_neg_sigmaOV {n v e : ℕ} (hv : v ≤ n)
    (f : Fin e → GradedFieldQuotient (ZMod 2) 2 n)
    (hf : ∀ l, f l ∈ oilUpToSubmodule (ZMod 2) n v 2 1) (i : ℕ) :
    - sigmaOV n v e 3 i ≤ (Module.finrank (ZMod 2) (syzygyQuotient f 3) : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf_deg : ∀ l, f l ∈ gradedComponent (ZMod 2) 2 n 2 := fun l ↦
    oilUpToSubmodule_le_gradedComponent (ZMod 2) n v 2 1 (hf l)
  let Φ : (Fin e → oilUpToSubmodule (ZMod 2) n v 1 i) →ₗ[ZMod 2]
      oilUpToSubmodule (ZMod 2) n v 3 (i + 1) :=
    { toFun := fun g ↦ ⟨∑ l : Fin e, (g l).1 * f l,
        Submodule.sum_mem _ fun l _ ↦ mul_mem_oilUpTo_add (by decide) (g l).2 (hf l)⟩
      map_add' := fun g h ↦ by ext1; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by ext1; simp [Finset.smul_sum] }
  have hdom : Module.finrank (ZMod 2) (Fin e → oilUpToSubmodule (ZMod 2) n v 1 i) =
      e * etaCount n v 1 i := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, finrank_oilUpToSubmodule (ZMod 2) hv]
  have hcod : Module.finrank (ZMod 2) (oilUpToSubmodule (ZMod 2) n v 3 (i + 1)) =
      etaCount n v 3 (i + 1) := finrank_oilUpToSubmodule (ZMod 2) hv 3 (i + 1)
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hle_cod : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ etaCount n v 3 (i + 1) :=
    hcod ▸ Submodule.finrank_le (LinearMap.range Φ)
  let ι : LinearMap.ker Φ →ₗ[ZMod 2] syzygySubmodule f 3 :=
    { toFun := fun g ↦ ⟨fun l ↦ (g.1 l).1, (mem_syzygySubmodule_iff f).mpr
        ⟨(mem_homogTupleSubmodule_iff).mpr (Or.inl ⟨by decide, fun l ↦
          oilUpToSubmodule_le_gradedComponent (ZMod 2) n v 1 i (g.1 l).2⟩),
          congrArg Subtype.val (LinearMap.mem_ker.mp g.2)⟩⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  have hι_inj : Function.Injective ι := fun a b hab ↦ by
    ext l
    exact congrFun (congrArg Subtype.val hab) l
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker Φ) ≤
      Module.finrank (ZMod 2) (syzygySubmodule f 3) :=
    LinearMap.finrank_le_finrank_of_injective hι_inj
  have hTbot := trivialSyzygySubmodule_eq_bot_of_lt_four (by decide : 3 < 4) hf_deg
  have hquot_eq : Module.finrank (ZMod 2) (syzygyQuotient f 3) =
      Module.finrank (ZMod 2) (syzygySubmodule f 3) := by
    have hadd : Module.finrank (ZMod 2) (syzygyQuotient f 3) +
        Module.finrank (ZMod 2)
          ((trivialSyzygySubmodule f 3).comap (syzygySubmodule f 3).subtype) =
        Module.finrank (ZMod 2) (syzygySubmodule f 3) :=
      Submodule.finrank_quotient_add_finrank
        ((trivialSyzygySubmodule f 3).comap (syzygySubmodule f 3).subtype)
    have hcom0 : (trivialSyzygySubmodule f 3).comap (syzygySubmodule f 3).subtype = ⊥ := by
      rw [hTbot, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr Subtype.val_injective]
    have hfin0 : Module.finrank (ZMod 2)
        ((trivialSyzygySubmodule f 3).comap (syzygySubmodule f 3).subtype) = 0 := by
      rw [hcom0, finrank_bot]
    omega
  have hsig : sigmaOV n v e 3 i =
      (etaCount n v 3 (i + 1) : ℤ) - (e : ℤ) * (etaCount n v 1 i : ℤ) := by
    unfold sigmaOV
    rw [Finset.sum_eq_single 0]
    · simp; ring
    · intro j _ hj0
      have hgt : ¬ 2 * j + 2 ≤ 3 := by omega
      simp [hgt]
    · intro habs; exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) habs
  have hsum_le : e * etaCount n v 1 i ≤
      etaCount n v 3 (i + 1) + Module.finrank (ZMod 2) (syzygyQuotient f 3) := by
    rw [hquot_eq]
    rw [hdom] at hrn
    omega
  have hsum_z : (e : ℤ) * (etaCount n v 1 i : ℤ) ≤
      (etaCount n v 3 (i + 1) : ℤ) + (Module.finrank (ZMod 2) (syzygyQuotient f 3) : ℤ) := by
    exact_mod_cast hsum_le
  rw [hsig]
  omega

/-- Unconditional degree-4 (`i = 1`) syzygy-quotient lower bound: for every homogeneous OV system
`f` of `e` equations in `n` variables with `v ≤ n` vinegar variables,
`dim_{𝔽₂}(Syz(f)_4 / T(f)_4) ≥ - sigmaOV n v e 4 1` (`main.tex:489-491`). -/
theorem finrank_syzygyQuotient_four_one_ge_neg_sigmaOV {n v e : ℕ} (hv : v ≤ n)
    (f : Fin e → GradedFieldQuotient (ZMod 2) 2 n)
    (hf : ∀ l, f l ∈ oilUpToSubmodule (ZMod 2) n v 2 1) :
    - sigmaOV n v e 4 1 ≤ (Module.finrank (ZMod 2) (syzygyQuotient f 4) : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf_deg : ∀ l, f l ∈ gradedComponent (ZMod 2) 2 n 2 := fun l ↦
    oilUpToSubmodule_le_gradedComponent (ZMod 2) n v 2 1 (hf l)
  let Φ : (Fin e → oilUpToSubmodule (ZMod 2) n v 2 1) →ₗ[ZMod 2]
      oilUpToSubmodule (ZMod 2) n v 4 2 :=
    { toFun := fun g ↦ ⟨∑ l : Fin e, (g l).1 * f l,
        Submodule.sum_mem _ fun l _ ↦ mul_mem_oilUpTo_add (by decide) (g l).2 (hf l)⟩
      map_add' := fun g h ↦ by ext1; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by ext1; simp [Finset.smul_sum] }
  have hdom : Module.finrank (ZMod 2) (Fin e → oilUpToSubmodule (ZMod 2) n v 2 1) =
      e * etaCount n v 2 1 := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, finrank_oilUpToSubmodule (ZMod 2) hv]
  have hcod : Module.finrank (ZMod 2) (oilUpToSubmodule (ZMod 2) n v 4 2) =
      etaCount n v 4 2 := finrank_oilUpToSubmodule (ZMod 2) hv 4 2
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hle_cod : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ etaCount n v 4 2 :=
    hcod ▸ Submodule.finrank_le (LinearMap.range Φ)
  let ι : LinearMap.ker Φ →ₗ[ZMod 2] syzygySubmodule f 4 :=
    { toFun := fun g ↦ ⟨fun l ↦ (g.1 l).1, (mem_syzygySubmodule_iff f).mpr
        ⟨(mem_homogTupleSubmodule_iff).mpr (Or.inl ⟨by decide, fun l ↦
          oilUpToSubmodule_le_gradedComponent (ZMod 2) n v 2 1 (g.1 l).2⟩),
          congrArg Subtype.val (LinearMap.mem_ker.mp g.2)⟩⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  have hι_inj : Function.Injective ι := fun a b hab ↦ by
    ext l
    exact congrFun (congrArg Subtype.val hab) l
  have hker_le : Module.finrank (ZMod 2) (LinearMap.ker Φ) ≤
      Module.finrank (ZMod 2) (syzygySubmodule f 4) :=
    LinearMap.finrank_le_finrank_of_injective hι_inj
  have hquot_add : Module.finrank (ZMod 2) (syzygyQuotient f 4) +
      Module.finrank (ZMod 2)
        ((trivialSyzygySubmodule f 4).comap (syzygySubmodule f 4).subtype) =
      Module.finrank (ZMod 2) (syzygySubmodule f 4) :=
    Submodule.finrank_quotient_add_finrank
      ((trivialSyzygySubmodule f 4).comap (syzygySubmodule f 4).subtype)
  have hcomap_eq : Module.finrank (ZMod 2)
      ((trivialSyzygySubmodule f 4).comap (syzygySubmodule f 4).subtype) =
      Module.finrank (ZMod 2) (trivialSyzygySubmodule f 4) := by
    have hle_range :
        trivialSyzygySubmodule f 4 ≤ LinearMap.range (syzygySubmodule f 4).subtype := by
      rw [Submodule.range_subtype]
      exact trivialSyzygySubmodule_le_syzygySubmodule f 4
    have hmap : ((trivialSyzygySubmodule f 4).comap (syzygySubmodule f 4).subtype).map
        (syzygySubmodule f 4).subtype = trivialSyzygySubmodule f 4 :=
      Submodule.map_comap_eq_self hle_range
    have heq := (Submodule.equivMapOfInjective (syzygySubmodule f 4).subtype Subtype.val_injective
      ((trivialSyzygySubmodule f 4).comap (syzygySubmodule f 4).subtype)).finrank_eq
    rwa [hmap] at heq
  have hT_le := finrank_trivialSyzygySubmodule_four_le f hf_deg
  have hsig : sigmaOV n v e 4 1 =
      (etaCount n v 4 2 : ℤ) - (e : ℤ) * (etaCount n v 2 1 : ℤ) + ((e + 1).choose 2 : ℤ) := by
    unfold sigmaOV
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have heta0 : etaCount n v 0 0 = 1 := by simp [etaCount_def]
    have h24 : (2 : ℕ) ≤ 4 := by decide
    simp only [Nat.reduceMul, Nat.reduceAdd, h24, le_rfl, ↓reduceIte, pow_zero, one_mul,
      Nat.sub_self, Nat.add_zero, Nat.choose_one_right, pow_one, neg_mul, heta0, Nat.cast_one]
    ring
  have hsum_le : e * etaCount n v 2 1 ≤
      etaCount n v 4 2 + Module.finrank (ZMod 2) (syzygyQuotient f 4) + (e + 1).choose 2 := by
    rw [hdom] at hrn
    rw [hcomap_eq] at hquot_add
    omega
  have hsum_z : (e : ℤ) * (etaCount n v 2 1 : ℤ) ≤
      (etaCount n v 4 2 : ℤ) + (Module.finrank (ZMod 2) (syzygyQuotient f 4) : ℤ) +
        ((e + 1).choose 2 : ℤ) := by
    exact_mod_cast hsum_le
  rw [hsig]
  omega

/-- Projection of an element of `S₂` onto its pure oil-oil quadratic monomial coordinates
(`𝓜^2_2 = monomialSetExactOil n v 2 2`). -/
def oilOilProj (n v : ℕ) :
    GradedFieldQuotient (ZMod 2) 2 n →ₗ[ZMod 2]
      ({ s : Finset (Fin n) // s ∈ monomialSetExactOil n v 2 2 } → ZMod 2) where
  toFun x s := sqfreeEquiv (ZMod 2) n x s.1
  map_add' x y := by ext s; simp
  map_smul' c x := by ext s; simp

lemma oilOilProj_eq_zero_of_mem_oilUpTo_one {n v : ℕ} {x : GradedFieldQuotient (ZMod 2) 2 n}
    (hx : x ∈ oilUpToSubmodule (ZMod 2) n v 2 1) :
    oilOilProj n v x = 0 := by
  rcases (mem_oilUpToSubmodule_iff (ZMod 2)).mp hx with ⟨_, hvan⟩
  ext ⟨s, hs⟩
  rcases mem_monomialSetExactOil.mp hs with ⟨hscard, hsoil⟩
  exact hvan s hscard (by omega)

private lemma fin_natAdd_injective {e u : ℕ} {r1 r2 : Fin u}
    (h : Fin.natAdd e r1 = Fin.natAdd e r2) : r1 = r2 := by
  ext; have := congrArg Fin.val h; simp at this; omega

private lemma fin_natAdd_ne_castAdd {e u : ℕ} (r : Fin u) (a : Fin e) :
    Fin.natAdd e r ≠ Fin.castAdd u a := by
  intro h; have := congrArg Fin.val h; simp at this; omega

private lemma mixed_trivialSyzygy_span_decomp {n e u : ℕ}
    {f : Fin e → GradedFieldQuotient (ZMod 2) 2 n}
    (hf_deg : ∀ l, f l ∈ gradedComponent (ZMod 2) 2 n 2)
    {q : Fin u → GradedFieldQuotient (ZMod 2) 2 n}
    (hq : ∀ r, q r ∈ gradedComponent (ZMod 2) 2 n 2)
    {w : Fin (e + u) → GradedFieldQuotient (ZMod 2) 2 n}
    (hw : w ∈ Submodule.span (ZMod 2)
      ((Set.range fun p : Fin (e + u) × Fin (e + u) ↦ koszulSyzygy (Fin.append f q) p.1 p.2) ∪
        (Set.range fun i : Fin (e + u) ↦ fieldSyzygy (Fin.append f q) i))) :
    ∃ (tF : Fin e → GradedFieldQuotient (ZMod 2) 2 n)
      (_ : tF ∈ trivialSyzygyModule f)
      (α : Fin e → Fin u → ZMod 2)
      (β : Fin u → Fin u → ZMod 2)
      (_ : ∀ r1 r2, ¬ r1 < r2 → β r1 r2 = 0)
      (γ : Fin u → ZMod 2),
      (∀ l : Fin e, w (Fin.castAdd u l) =
        tF l + ∑ r : Fin u, α l r • q r) ∧
      (∀ r0 : Fin u, w (Fin.natAdd e r0) =
        (∑ l : Fin e, α l r0 • f l) +
        (∑ r1 : Fin u, (β r1 r0 + β r0 r1) • q r1) +
        γ r0 • q r0) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set P := Fin.append f q
  have hP_deg : ∀ idx, P idx ∈ gradedComponent (ZMod 2) 2 n 2 :=
    Fin.addCases (motive := fun idx ↦ P idx ∈ gradedComponent (ZMod 2) 2 n 2)
      (fun l ↦ by dsimp only [P]; rw [Fin.append_left]; exact hf_deg l)
      (fun r ↦ by dsimp only [P]; rw [Fin.append_right]; exact hq r)
  change w ∈ Submodule.span (ZMod 2)
    ((Set.range fun p : Fin (e + u) × Fin (e + u) ↦ koszulSyzygy P p.1 p.2) ∪
      (Set.range fun i : Fin (e + u) ↦ fieldSyzygy P i)) at hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro u_gen (⟨⟨p1, p2⟩, rfl⟩ | ⟨p1, rfl⟩)
    · dsimp only
      refine Fin.addCases (fun a1 ↦ ?_) (fun b1 ↦ ?_) p1
      · refine Fin.addCases (fun a2 ↦ ?_) (fun b2 ↦ ?_) p2
        · refine ⟨koszulSyzygy f a1 a2,
            (trivialSyzygyModule_def f).symm ▸ Submodule.subset_span (Or.inl ⟨(a1, a2), rfl⟩),
            0, 0, fun _ _ _ ↦ rfl, 0, fun l ↦ ?_, fun r0 ↦ ?_⟩
          · simp [koszulSyzygy_def, Pi.single_apply, Fin.castAdd_inj, P]
          · simp [koszulSyzygy_def, fin_natAdd_ne_castAdd]
        · refine ⟨0, Submodule.zero_mem _,
            fun l r ↦ if l = a1 ∧ r = b2 then 1 else 0,
            0, fun _ _ _ ↦ rfl, 0, fun l ↦ ?_, fun r0 ↦ ?_⟩
          · rw [koszulSyzygy_def, Pi.sub_apply, sub_eq_add_neg, sqfree_char2_neg']
            simp only [Pi.zero_apply, zero_add]
            have hne : Fin.castAdd u l ≠ Fin.natAdd e b2 := (fin_natAdd_ne_castAdd b2 l).symm
            rw [Pi.single_eq_of_ne hne, add_zero]
            rw [Finset.sum_eq_single b2]
            · by_cases hl : l = a1
              · subst hl; simp [P]
              · simp [hl]
            · intro r _ hrb; simp [hrb]
            · intro habs; exact absurd (Finset.mem_univ b2) habs
          · rw [koszulSyzygy_def, Pi.sub_apply, sub_eq_add_neg, sqfree_char2_neg']
            simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
            have hne : Fin.natAdd e r0 ≠ Fin.castAdd u a1 := fin_natAdd_ne_castAdd r0 a1
            rw [Pi.single_eq_of_ne hne, zero_add]
            rw [Finset.sum_eq_single a1]
            · by_cases hr : r0 = b2
              · subst hr; simp [P]
              · simp [hr]
            · intro l _ hla; simp [hla]
            · intro habs; exact absurd (Finset.mem_univ a1) habs
      · refine Fin.addCases (fun a2 ↦ ?_) (fun b2 ↦ ?_) p2
        · refine ⟨0, Submodule.zero_mem _,
            fun l r ↦ if l = a2 ∧ r = b1 then 1 else 0,
            0, fun _ _ _ ↦ rfl, 0, fun l ↦ ?_, fun r0 ↦ ?_⟩
          · rw [koszulSyzygy_def, Pi.sub_apply, sub_eq_add_neg, sqfree_char2_neg']
            simp only [Pi.zero_apply, zero_add]
            have hne : Fin.castAdd u l ≠ Fin.natAdd e b1 := (fin_natAdd_ne_castAdd b1 l).symm
            rw [Pi.single_eq_of_ne hne, zero_add]
            rw [Finset.sum_eq_single b1]
            · by_cases hl : l = a2
              · subst hl; simp [P]
              · simp [hl]
            · intro r _ hrb; simp [hrb]
            · intro habs; exact absurd (Finset.mem_univ b1) habs
          · rw [koszulSyzygy_def, Pi.sub_apply, sub_eq_add_neg, sqfree_char2_neg']
            simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
            have hne : Fin.natAdd e r0 ≠ Fin.castAdd u a2 := fin_natAdd_ne_castAdd r0 a2
            rw [Pi.single_eq_of_ne hne, add_zero]
            rw [Finset.sum_eq_single a2]
            · by_cases hr : r0 = b1
              · subst hr; simp [P]
              · simp [hr]
            · intro l _ hla; simp [hla]
            · intro habs; exact absurd (Finset.mem_univ a2) habs
        · rcases lt_trichotomy b1 b2 with hlt_b | rfl | hgt_b
          · refine ⟨0, Submodule.zero_mem _, 0,
              fun r1 r2 ↦ if r1 = b1 ∧ r2 = b2 then 1 else 0,
              fun r1 r2 hnot ↦ by
                dsimp only
                split_ifs with h
                · exact absurd (h.1 ▸ h.2 ▸ hlt_b) hnot
                · rfl,
              0, fun l ↦ ?_, fun r0 ↦ ?_⟩
            · simp only [koszulSyzygy_def, Pi.sub_apply, Pi.zero_apply,
                zero_smul, Finset.sum_const_zero, add_zero]
              rw [Pi.single_eq_of_ne (fin_natAdd_ne_castAdd b1 l).symm,
                Pi.single_eq_of_ne (fin_natAdd_ne_castAdd b2 l).symm, sub_self]
            · rw [koszulSyzygy_def, Pi.sub_apply, sub_eq_add_neg, sqfree_char2_neg']
              simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, add_zero]
              by_cases hr1 : r0 = b1
              · subst hr1
                have hne : Fin.natAdd e r0 ≠ Fin.natAdd e b2 :=
                  fun h ↦ (ne_of_lt hlt_b) (fin_natAdd_injective h)
                rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
                rw [Finset.sum_eq_single b2]
                · simp [ne_of_gt hlt_b, P]
                · intro r _ hrb; simp [hrb, ne_of_lt hlt_b]
                · intro habs; exact absurd (Finset.mem_univ b2) habs
              · by_cases hr2 : r0 = b2
                · subst hr2
                  have hne : Fin.natAdd e r0 ≠ Fin.natAdd e b1 :=
                    fun h ↦ (ne_of_lt hlt_b) (fin_natAdd_injective h).symm
                  rw [Pi.single_eq_of_ne hne, Pi.single_eq_same, zero_add]
                  rw [Finset.sum_eq_single b1]
                  · simp [ne_of_lt hlt_b, P]
                  · intro r _ hrb; simp [hrb, ne_of_gt hlt_b]
                  · intro habs; exact absurd (Finset.mem_univ b1) habs
                · have hne1 : Fin.natAdd e r0 ≠ Fin.natAdd e b1 :=
                    fun h ↦ hr1 (fin_natAdd_injective h)
                  have hne2 : Fin.natAdd e r0 ≠ Fin.natAdd e b2 :=
                    fun h ↦ hr2 (fin_natAdd_injective h)
                  rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, add_zero]
                  symm
                  refine Finset.sum_eq_zero fun r _ ↦ ?_
                  simp [hr1, hr2]
          · refine ⟨0, Submodule.zero_mem _, 0, 0, fun _ _ _ ↦ rfl, 0, fun _ ↦ ?_,
              fun _ ↦ ?_⟩ <;> simp [koszulSyzygy_def]
          · refine ⟨0, Submodule.zero_mem _, 0,
              fun r1 r2 ↦ if r1 = b2 ∧ r2 = b1 then 1 else 0,
              fun r1 r2 hnot ↦ by
                dsimp only
                split_ifs with h
                · exact absurd (h.1 ▸ h.2 ▸ hgt_b) hnot
                · rfl,
              0, fun l ↦ ?_, fun r0 ↦ ?_⟩
            · simp only [koszulSyzygy_def, Pi.sub_apply, Pi.zero_apply,
                zero_smul, Finset.sum_const_zero, add_zero]
              rw [Pi.single_eq_of_ne (fin_natAdd_ne_castAdd b1 l).symm,
                Pi.single_eq_of_ne (fin_natAdd_ne_castAdd b2 l).symm, sub_self]
            · rw [koszulSyzygy_def, Pi.sub_apply, sub_eq_add_neg, sqfree_char2_neg']
              simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, add_zero]
              by_cases hr1 : r0 = b1
              · subst hr1
                have hne : Fin.natAdd e r0 ≠ Fin.natAdd e b2 :=
                  fun h ↦ (ne_of_gt hgt_b) (fin_natAdd_injective h)
                rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
                rw [Finset.sum_eq_single b2]
                · simp [ne_of_lt hgt_b, P]
                · intro r _ hrb; simp [hrb, ne_of_gt hgt_b]
                · intro habs; exact absurd (Finset.mem_univ b2) habs
              · by_cases hr2 : r0 = b2
                · subst hr2
                  have hne : Fin.natAdd e r0 ≠ Fin.natAdd e b1 :=
                    fun h ↦ (ne_of_gt hgt_b) (fin_natAdd_injective h).symm
                  rw [Pi.single_eq_of_ne hne, Pi.single_eq_same, zero_add]
                  rw [Finset.sum_eq_single b1]
                  · simp [ne_of_gt hgt_b, P]
                  · intro r _ hrb; simp [hrb, ne_of_lt hgt_b]
                  · intro habs; exact absurd (Finset.mem_univ b1) habs
                · have hne1 : Fin.natAdd e r0 ≠ Fin.natAdd e b1 :=
                    fun h ↦ hr1 (fin_natAdd_injective h)
                  have hne2 : Fin.natAdd e r0 ≠ Fin.natAdd e b2 :=
                    fun h ↦ hr2 (fin_natAdd_injective h)
                  rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, add_zero]
                  symm
                  refine Finset.sum_eq_zero fun r _ ↦ ?_
                  simp [hr1, hr2]
    · dsimp only
      refine Fin.addCases (fun a1 ↦ ?_) (fun b1 ↦ ?_) p1
      · refine ⟨fieldSyzygy f a1,
          (trivialSyzygyModule_def f).symm ▸ Submodule.subset_span (Or.inr ⟨a1, rfl⟩),
          0, 0, fun _ _ _ ↦ rfl, 0, fun l ↦ ?_, fun r0 ↦ ?_⟩
        · rw [fieldSyzygy_eq_single P _
            (sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) (hP_deg _)) (by decide),
            fieldSyzygy_eq_single f a1
            (sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) (hf_deg a1)) (by decide)]
          simp [Pi.single_apply, Fin.castAdd_inj, P]
        · rw [fieldSyzygy_eq_single P _
            (sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) (hP_deg _)) (by decide)]
          simp [Pi.single_eq_of_ne (fin_natAdd_ne_castAdd r0 a1)]
      · refine ⟨0, Submodule.zero_mem _, 0, 0, fun _ _ _ ↦ rfl, Pi.single b1 1,
          fun l ↦ ?_, fun r0 ↦ ?_⟩
        · rw [fieldSyzygy_eq_single P _
            (sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) (hP_deg _)) (by decide)]
          simp [Pi.single_eq_of_ne (fin_natAdd_ne_castAdd b1 l).symm]
        · rw [fieldSyzygy_eq_single P _
            (sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) (hP_deg _)) (by decide)]
          by_cases hr : r0 = b1 <;> simp [hr, Fin.natAdd_inj, P]
  · exact ⟨0, Submodule.zero_mem _, 0, 0, fun _ _ _ ↦ rfl, 0, by simp, by simp⟩
  · rintro x y _ _ ⟨t1, ht1, α1, β1, hβ1, γ1, hx1, hx2⟩
      ⟨t2, ht2, α2, β2, hβ2, γ2, hy1, hy2⟩
    refine ⟨t1 + t2, Submodule.add_mem _ ht1 ht2, α1 + α2, β1 + β2,
      fun r1 r2 hn ↦ by simp [hβ1 r1 r2 hn, hβ2 r1 r2 hn], γ1 + γ2,
      fun l ↦ ?_, fun r0 ↦ ?_⟩
    · simp only [Pi.add_apply, hx1 l, hy1 l, add_smul, Finset.sum_add_distrib]
      abel
    · simp only [Pi.add_apply, hx2 r0, hy2 r0, add_smul, Finset.sum_add_distrib]
      abel
  · rintro r x _ ⟨t, ht, α, β, hβ, γ, hx1, hx2⟩
    refine ⟨(algebraMap (ZMod 2) _ r) • t, Submodule.smul_mem _ _ ht, r • α, r • β,
      fun r1 r2 hn ↦ by simp [hβ r1 r2 hn], r • γ, fun l ↦ ?_, fun r0 ↦ ?_⟩
    · have hsm : ∀ y : GradedFieldQuotient (ZMod 2) 2 n,
          (algebraMap (ZMod 2) _ r) • y = r • y := fun y ↦ by
        rw [Algebra.smul_def r y, smul_eq_mul]
      simp only [Pi.smul_apply, hx1 l, smul_add, hsm, Finset.smul_sum, smul_smul, smul_eq_mul]
    · simp only [Pi.smul_apply, hx2 r0, smul_add, Finset.smul_sum, smul_smul, smul_eq_mul,
        mul_add]

private def mixedEvalMap {n v e u : ℕ}
    {f : Fin e → GradedFieldQuotient (ZMod 2) 2 n}
    (hf : ∀ l, f l ∈ oilUpToSubmodule (ZMod 2) n v 2 1)
    {q : Fin u → GradedFieldQuotient (ZMod 2) 2 n}
    (hq : ∀ r, q r ∈ gradedComponent (ZMod 2) 2 n 2) :
    ((Fin e → oilUpToSubmodule (ZMod 2) n v 2 1) ×
      (Fin u → oilUpToSubmodule (ZMod 2) n v 2 0)) →ₗ[ZMod 2]
      oilUpToSubmodule (ZMod 2) n v 4 2 where
  toFun p := ⟨(∑ l : Fin e, (p.1 l).1 * f l) + (∑ r : Fin u, (p.2 r).1 * q r), by
    have hq_up2 : ∀ r, q r ∈ oilUpToSubmodule (ZMod 2) n v 2 2 := fun r ↦ by
      rw [mem_oilUpToSubmodule_iff]
      refine ⟨hq r, fun s _ ho ↦ ?_⟩
      have hle := oilCount_le_card v s; omega
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun l _ ↦ mul_mem_oilUpTo_add (by decide) (p.1 l).2 (hf l))
      (Submodule.sum_mem _ fun r _ ↦ mul_mem_oilUpTo_add (by decide) (p.2 r).2 (hq_up2 r))⟩
  map_add' a b := by
    ext1; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, add_mul,
      Finset.sum_add_distrib]; ring
  map_smul' c a := by
    ext1; simp [smul_add, Finset.smul_sum]

private lemma mixedEvalMap_val {n v e u : ℕ}
    {f : Fin e → GradedFieldQuotient (ZMod 2) 2 n}
    (hf : ∀ l, f l ∈ oilUpToSubmodule (ZMod 2) n v 2 1)
    {q : Fin u → GradedFieldQuotient (ZMod 2) 2 n}
    (hq : ∀ r, q r ∈ gradedComponent (ZMod 2) 2 n 2)
    (p : (Fin e → oilUpToSubmodule (ZMod 2) n v 2 1) ×
      (Fin u → oilUpToSubmodule (ZMod 2) n v 2 0)) :
    (mixedEvalMap hf hq p).1 =
      (∑ l : Fin e, (p.1 l).1 * f l) + (∑ r : Fin u, (p.2 r).1 * q r) := rfl

private def mixedKerIncl {n v e u : ℕ}
    {f : Fin e → GradedFieldQuotient (ZMod 2) 2 n}
    (hf : ∀ l, f l ∈ oilUpToSubmodule (ZMod 2) n v 2 1)
    {q : Fin u → GradedFieldQuotient (ZMod 2) 2 n}
    (hq : ∀ r, q r ∈ gradedComponent (ZMod 2) 2 n 2) :
    LinearMap.ker (mixedEvalMap hf hq) →ₗ[ZMod 2] syzygySubmodule (Fin.append f q) 4 where
  toFun g :=
    ⟨Fin.append (fun l ↦ (g.1.1 l).1) (fun r ↦ (g.1.2 r).1),
      (mem_syzygySubmodule_iff (Fin.append f q)).mpr
        ⟨(mem_homogTupleSubmodule_iff).mpr (Or.inl ⟨by decide,
          Fin.addCases
            (motive := fun idx ↦
              Fin.append (fun l ↦ (g.1.1 l).1) (fun r ↦ (g.1.2 r).1) idx ∈
                gradedComponent (ZMod 2) 2 n (4 - 2))
            (fun l ↦ by
              rw [Fin.append_left]
              exact oilUpToSubmodule_le_gradedComponent (ZMod 2) n v 2 1 (g.1.1 l).2)
            (fun r ↦ by
              rw [Fin.append_right]
              exact oilUpToSubmodule_le_gradedComponent (ZMod 2) n v 2 0 (g.1.2 r).2)⟩),
          by
            rw [Fin.sum_univ_add]
            have hker :
                (∑ l : Fin e, (g.1.1 l).1 * f l) + (∑ r : Fin u, (g.1.2 r).1 * q r) = 0 :=
              (mixedEvalMap_val hf hq g.1).symm.trans
                (congrArg Subtype.val (LinearMap.mem_ker.mp g.2))
            simpa only [Fin.append_left, Fin.append_right] using hker⟩⟩
  map_add' a b := Subtype.ext <| funext fun idx ↦ by
    refine Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_) idx
    · dsimp only [Submodule.coe_add, Pi.add_apply]
      rw [Fin.append_left, Fin.append_left, Fin.append_left]; rfl
    · dsimp only [Submodule.coe_add, Pi.add_apply]
      rw [Fin.append_right, Fin.append_right, Fin.append_right]; rfl
  map_smul' c a := Subtype.ext <| funext fun idx ↦ by
    refine Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_) idx
    · dsimp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply]
      rw [Fin.append_left, Fin.append_left]; rfl
    · dsimp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply]
      rw [Fin.append_right, Fin.append_right]; rfl

private lemma mixedKerIncl_val {n v e u : ℕ}
    {f : Fin e → GradedFieldQuotient (ZMod 2) 2 n}
    (hf : ∀ l, f l ∈ oilUpToSubmodule (ZMod 2) n v 2 1)
    {q : Fin u → GradedFieldQuotient (ZMod 2) 2 n}
    (hq : ∀ r, q r ∈ gradedComponent (ZMod 2) 2 n 2)
    (g : LinearMap.ker (mixedEvalMap hf hq)) :
    (mixedKerIncl hf hq g).1 = Fin.append (fun l ↦ (g.1.1 l).1) (fun r ↦ (g.1.2 r).1) := rfl

private lemma mixedKerIncl_injective {n v e u : ℕ}
    {f : Fin e → GradedFieldQuotient (ZMod 2) 2 n}
    (hf : ∀ l, f l ∈ oilUpToSubmodule (ZMod 2) n v 2 1)
    {q : Fin u → GradedFieldQuotient (ZMod 2) 2 n}
    (hq : ∀ r, q r ∈ gradedComponent (ZMod 2) 2 n 2) :
    Function.Injective (mixedKerIncl hf hq) := fun a b hab ↦ by
  apply Subtype.ext; apply Prod.ext
  · ext l
    have h := congrFun (congrArg Subtype.val hab) (Fin.castAdd u l)
    rwa [mixedKerIncl_val, mixedKerIncl_val, Fin.append_left, Fin.append_left] at h
  · ext r
    have h := congrFun (congrArg Subtype.val hab) (Fin.natAdd e r)
    rwa [mixedKerIncl_val, mixedKerIncl_val, Fin.append_right, Fin.append_right] at h

private def mixedTrivialEmb {n e u : ℕ}
    (f : Fin e → GradedFieldQuotient (ZMod 2) 2 n)
    (q : Fin u → GradedFieldQuotient (ZMod 2) 2 n) :
    trivialSyzygySubmodule f 4 →ₗ[ZMod 2] syzygySubmodule (Fin.append f q) 4 where
  toFun t :=
    ⟨Fin.append t.1 0, (mem_syzygySubmodule_iff (Fin.append f q)).mpr
      ⟨(mem_homogTupleSubmodule_iff).mpr (Or.inl ⟨by decide,
        Fin.addCases
          (motive := fun idx ↦ Fin.append t.1 0 idx ∈ gradedComponent (ZMod 2) 2 n (4 - 2))
          (fun l ↦ by
            rw [Fin.append_left]
            rcases (mem_homogTupleSubmodule_iff).mp
              ((mem_syzygySubmodule_iff f).mp ((mem_trivialSyzygySubmodule_iff f).mp t.2).2).1
              with ⟨_, hd⟩ | ⟨hlt, _⟩
            · exact hd l
            · omega)
          (fun r ↦ by rw [Fin.append_right]; exact Submodule.zero_mem _)⟩),
        by
          rw [Fin.sum_univ_add]
          simp [((mem_syzygySubmodule_iff f).mp ((mem_trivialSyzygySubmodule_iff f).mp t.2).2).2]⟩⟩
  map_add' a b := Subtype.ext <| funext fun idx ↦ by
    refine Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_) idx
    · dsimp only [Submodule.coe_add, Pi.add_apply]
      rw [Fin.append_left, Fin.append_left, Fin.append_left]; rfl
    · dsimp only [Submodule.coe_add, Pi.add_apply, Pi.zero_apply]
      rw [Fin.append_right, Fin.append_right, Fin.append_right]; simp
  map_smul' c a := Subtype.ext <| funext fun idx ↦ by
    refine Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_) idx
    · dsimp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply]
      rw [Fin.append_left, Fin.append_left]; rfl
    · dsimp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, Pi.zero_apply]
      rw [Fin.append_right, Fin.append_right]; simp

private lemma mixedTrivialEmb_val {n e u : ℕ}
    (f : Fin e → GradedFieldQuotient (ZMod 2) 2 n)
    (q : Fin u → GradedFieldQuotient (ZMod 2) 2 n)
    (t : trivialSyzygySubmodule f 4) :
    (mixedTrivialEmb f q t).1 = Fin.append t.1 0 := rfl

private lemma mixed_inter_le_range_embF {n v e u : ℕ}
    {f : Fin e → GradedFieldQuotient (ZMod 2) 2 n}
    (hf : ∀ l, f l ∈ oilUpToSubmodule (ZMod 2) n v 2 1)
    {q : Fin u → GradedFieldQuotient (ZMod 2) 2 n}
    (hq : ∀ r, q r ∈ gradedComponent (ZMod 2) 2 n 2)
    (hlin : LinearIndependent (ZMod 2) (fun r ↦ oilOilProj n v (q r))) :
    LinearMap.range (mixedKerIncl hf hq) ⊓
      (trivialSyzygySubmodule (Fin.append f q) 4).comap
        (syzygySubmodule (Fin.append f q) 4).subtype ≤
      LinearMap.range (mixedTrivialEmb f q) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf_deg : ∀ l, f l ∈ gradedComponent (ZMod 2) 2 n 2 := fun l ↦
    oilUpToSubmodule_le_gradedComponent (ZMod 2) n v 2 1 (hf l)
  set P := Fin.append f q
  have hP_deg : ∀ idx, P idx ∈ gradedComponent (ZMod 2) 2 n 2 :=
    Fin.addCases (motive := fun idx ↦ P idx ∈ gradedComponent (ZMod 2) 2 n 2)
      (fun l ↦ by dsimp only [P]; rw [Fin.append_left]; exact hf_deg l)
      (fun r ↦ by dsimp only [P]; rw [Fin.append_right]; exact hq r)
  rintro x ⟨⟨g, rfl⟩, hhT⟩
  have hh_oil0 : ∀ idx, oilOilProj n v ((mixedKerIncl hf hq g).1 idx) = 0 :=
    Fin.addCases (motive := fun idx ↦ oilOilProj n v ((mixedKerIncl hf hq g).1 idx) = 0)
      (fun l ↦ by
        rw [mixedKerIncl_val, Fin.append_left]
        exact oilOilProj_eq_zero_of_mem_oilUpTo_one (g.1.1 l).2)
      (fun r ↦ by
        have h01 : (g.1.2 r).1 ∈ oilUpToSubmodule (ZMod 2) n v 2 1 := by
          rcases (mem_oilUpToSubmodule_iff (ZMod 2)).mp (g.1.2 r).2 with ⟨hd, hv0⟩
          exact (mem_oilUpToSubmodule_iff (ZMod 2)).mpr ⟨hd, fun s hs ho ↦ hv0 s hs (by omega)⟩
        rw [mixedKerIncl_val, Fin.append_right]
        exact oilOilProj_eq_zero_of_mem_oilUpTo_one h01)
  rcases (mem_trivialSyzygySubmodule_iff P).mp hhT with ⟨hhM, _⟩
  rcases (mem_homogTupleSubmodule_iff).mp
      ((mem_syzygySubmodule_iff P).mp (mixedKerIncl hf hq g).2).1 with
    ⟨_, hhdeg⟩ | ⟨hlt, _⟩
  · have hproj :
        (fun idx ↦ homogProj (ZMod 2) n 2 ((mixedKerIncl hf hq g).1 idx)) =
          (mixedKerIncl hf hq g).1 := by
      ext idx
      exact (homogProj_of_mem_gradedComponent (hhdeg idx)).trans (by simp)
    have hspan := tupleHomogProj_two_mem_span_gens hP_deg hhM
    dsimp only [Submodule.coe_subtype] at hspan
    rw [hproj] at hspan
    rcases mixed_trivialSyzygy_span_decomp hf_deg hq hspan with
      ⟨tF, htF, α, β, hβ_tri, γ, hcast, hnat⟩
    have htF_oil0 : ∀ l : Fin e, oilOilProj n v (homogProj (ZMod 2) n 2 (tF l)) = 0 := by
      intro l
      have htl_mem := tupleHomogProj_two_mem_span_gens hf_deg htF
      suffices ∀ w ∈ Submodule.span (ZMod 2)
          ((Set.range fun p : Fin e × Fin e ↦ koszulSyzygy f p.1 p.2) ∪
            (Set.range fun i : Fin e ↦ fieldSyzygy f i)),
          oilOilProj n v (w l) = 0 from this _ htl_mem
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by simp [ha, hb])
        (fun c a _ ha ↦ by simp [ha]) hw
      rintro u_gen hu
      have hu_up1 : u_gen l ∈ oilUpToSubmodule (ZMod 2) n v 2 1 := by
        rcases hu with ⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩
        · dsimp only
          rw [koszulSyzygy_def, Pi.sub_apply]
          refine Submodule.sub_mem _ ?_ ?_
          · by_cases hil : i = l
            · subst hil; simpa using hf j
            · simp [Pi.single_eq_of_ne (Ne.symm hil)]
          · by_cases hjl : j = l
            · subst hjl; simpa using hf i
            · simp [Pi.single_eq_of_ne (Ne.symm hjl)]
        · dsimp only
          rw [fieldSyzygy_eq_single f i
            (sq_eq_zero_of_mem_gradedComponent_zmod2 (by decide) (hf_deg i)) (by decide)]
          by_cases hil : i = l
          · subst hil; simpa using hf i
          · simp [Pi.single_eq_of_ne (Ne.symm hil)]
      exact oilOilProj_eq_zero_of_mem_oilUpTo_one hu_up1
    have hα0 : ∀ l r, α l r = 0 := by
      intro l
      have hhl := hcast l
      have hdeg_lhs : (mixedKerIncl hf hq g).1 (Fin.castAdd u l) ∈
          gradedComponent (ZMod 2) 2 n 2 := hhdeg (Fin.castAdd u l)
      have hdeg_sum : (∑ r : Fin u, α l r • q r) ∈ gradedComponent (ZMod 2) 2 n 2 :=
        Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hq r)
      have hproj_eq := congrArg (oilOilProj n v ∘ homogProj (ZMod 2) n 2) hhl
      simp only [Function.comp_apply, map_add,
        homogProj_of_mem_gradedComponent hdeg_lhs,
        homogProj_of_mem_gradedComponent hdeg_sum, ↓reduceIte,
        hh_oil0 (Fin.castAdd u l), htF_oil0 l, zero_add, map_sum, map_smul] at hproj_eq
      exact Fintype.linearIndependent_iff.mp hlin (α l) hproj_eq.symm
    have hβγ0 : (∀ r1 r2, β r1 r2 = 0) ∧ (∀ r0, γ r0 = 0) := by
      have hall : ∀ r0 r1 : Fin u,
          (β r1 r0 + β r0 r1 + if r1 = r0 then γ r0 else 0) = 0 := by
        intro r0
        have hhr := congrArg (oilOilProj n v) (hnat r0)
        simp only [hh_oil0 (Fin.natAdd e r0), map_add, map_sum, map_smul,
          fun l ↦ oilOilProj_eq_zero_of_mem_oilUpTo_one (hf l), smul_zero,
          Finset.sum_const_zero, zero_add] at hhr
        have hcomb : (∑ r1 : Fin u, (β r1 r0 + β r0 r1) • oilOilProj n v (q r1)) +
            γ r0 • oilOilProj n v (q r0) =
            ∑ r1 : Fin u,
              (β r1 r0 + β r0 r1 + if r1 = r0 then γ r0 else 0) • oilOilProj n v (q r1) := by
          have hsplit : ∀ r1 : Fin u,
              (β r1 r0 + β r0 r1 + if r1 = r0 then γ r0 else 0) • oilOilProj n v (q r1) =
              (β r1 r0 + β r0 r1) • oilOilProj n v (q r1) +
                (if r1 = r0 then γ r0 else 0) • oilOilProj n v (q r1) :=
            fun r1 ↦ add_smul (β r1 r0 + β r0 r1) _ _
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single r0]
          · simp
          · intro r1 _ hne; simp [hne]
          · intro habs; exact absurd (Finset.mem_univ r0) habs
        rw [hcomb] at hhr
        exact Fintype.linearIndependent_iff.mp hlin _ hhr.symm
      refine ⟨fun r1 r2 ↦ ?_, fun r0 ↦ ?_⟩
      · by_cases hlt_r : r1 < r2
        · have h := hall r2 r1
          have hne : r1 ≠ r2 := ne_of_lt hlt_r
          have h0 : β r2 r1 = 0 := hβ_tri r2 r1 (not_lt_of_gt hlt_r)
          simpa [hne, h0] using h
        · exact hβ_tri r1 r2 hlt_r
      · have h := hall r0 r0
        have h0 : β r0 r0 = 0 := hβ_tri r0 r0 (lt_irrefl r0)
        simpa [h0] using h
    have hlast0 : ∀ r0 : Fin u, (mixedKerIncl hf hq g).1 (Fin.natAdd e r0) = 0 := fun r0 ↦ by
      rw [hnat r0]
      simp [hα0, hβγ0.1, hβγ0.2]
    have hfirst_eq : ∀ l : Fin e, (mixedKerIncl hf hq g).1 (Fin.castAdd u l) = tF l := fun l ↦ by
      rw [hcast l]; simp [hα0]
    have htF_deg : ∀ l : Fin e, tF l ∈ gradedComponent (ZMod 2) 2 n 2 := fun l ↦
      hfirst_eq l ▸ hhdeg (Fin.castAdd u l)
    have htF_syz : tF ∈ syzygySubmodule f 4 := by
      rw [mem_syzygySubmodule_iff]
      refine ⟨(mem_homogTupleSubmodule_iff).mpr (Or.inl ⟨by decide, htF_deg⟩), ?_⟩
      have hev := ((mem_syzygySubmodule_iff P).mp (mixedKerIncl hf hq g).2).2
      rw [Fin.sum_univ_add] at hev
      simpa [P, hfirst_eq, hlast0] using hev
    refine ⟨⟨tF, (mem_trivialSyzygySubmodule_iff f).mpr ⟨htF, htF_syz⟩⟩,
      Subtype.ext <| funext fun idx ↦ ?_⟩
    rw [mixedTrivialEmb_val]
    refine Fin.addCases (fun l ↦ ?_) (fun r0 ↦ ?_) idx
    · exact (Fin.append_left tF 0 l).trans (hfirst_eq l).symm
    · exact (Fin.append_right tF 0 r0).trans (hlast0 r0).symm
  · omega

/-- Degree-4 mixed syzygy-quotient lower bound (`main.tex:548, 563-570`): when the pure oil-oil
parts of `q₁, ..., q_u` are `𝔽₂`-linearly independent, the mixed system `P = Fin.append f q`
satisfies `dim_{𝔽₂}(Syz(P)_4 / T(P)_4) ≥ - sigmaMixed n v e u 4 1`. -/
theorem finrank_syzygyQuotient_mixed_four_one_ge {n v e u : ℕ} (hv : v ≤ n)
    (f : Fin e → GradedFieldQuotient (ZMod 2) 2 n)
    (hf : ∀ l, f l ∈ oilUpToSubmodule (ZMod 2) n v 2 1)
    (q : Fin u → GradedFieldQuotient (ZMod 2) 2 n)
    (hq : ∀ r, q r ∈ gradedComponent (ZMod 2) 2 n 2)
    (hlin : LinearIndependent (ZMod 2) (fun r ↦ oilOilProj n v (q r))) :
    - sigmaMixed n v e u 4 1 ≤
      (Module.finrank (ZMod 2) (syzygyQuotient (Fin.append f q) 4) : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf_deg : ∀ l, f l ∈ gradedComponent (ZMod 2) 2 n 2 := fun l ↦
    oilUpToSubmodule_le_gradedComponent (ZMod 2) n v 2 1 (hf l)
  have hdom : Module.finrank (ZMod 2)
      ((Fin e → oilUpToSubmodule (ZMod 2) n v 2 1) ×
        (Fin u → oilUpToSubmodule (ZMod 2) n v 2 0)) =
      e * etaCount n v 2 1 + u * v.choose 2 := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin, smul_eq_mul, smul_eq_mul, finrank_oilUpToSubmodule (ZMod 2) hv,
      finrank_oilUpToSubmodule (ZMod 2) hv]
    have heta20 : etaCount n v 2 0 = v.choose 2 := by simp [etaCount_def]
    rw [heta20]
  have hcod : Module.finrank (ZMod 2) (oilUpToSubmodule (ZMod 2) n v 4 2) =
      etaCount n v 4 2 := finrank_oilUpToSubmodule (ZMod 2) hv 4 2
  have hrn := LinearMap.finrank_range_add_finrank_ker (mixedEvalMap hf hq)
  have hle_cod : Module.finrank (ZMod 2) (LinearMap.range (mixedEvalMap hf hq)) ≤
      etaCount n v 4 2 :=
    hcod ▸ Submodule.finrank_le (LinearMap.range (mixedEvalMap hf hq))
  set P := Fin.append f q
  set W := LinearMap.range (mixedKerIncl hf hq)
  set Tcom := (trivialSyzygySubmodule P 4).comap (syzygySubmodule P 4).subtype
  have hW_dim : Module.finrank (ZMod 2) W =
      Module.finrank (ZMod 2) (LinearMap.ker (mixedEvalMap hf hq)) :=
    LinearMap.finrank_range_of_inj (mixedKerIncl_injective hf hq)
  have hinter_dim_le : Module.finrank (ZMod 2) ↥(W ⊓ Tcom) ≤ (e + 1).choose 2 := by
    calc Module.finrank (ZMod 2) ↥(W ⊓ Tcom)
      _ ≤ Module.finrank (ZMod 2) (LinearMap.range (mixedTrivialEmb f q)) :=
          Submodule.finrank_mono (mixed_inter_le_range_embF hf hq hlin)
      _ ≤ Module.finrank (ZMod 2) (trivialSyzygySubmodule f 4) :=
          LinearMap.finrank_range_le (mixedTrivialEmb f q)
      _ ≤ (e + 1).choose 2 := finrank_trivialSyzygySubmodule_four_le f hf_deg
  let qMap : W →ₗ[ZMod 2] syzygyQuotient P 4 :=
    (Submodule.mkQ Tcom).comp W.subtype
  have hker_qMap : LinearMap.ker qMap = (W ⊓ Tcom).comap W.subtype := by
    rw [show qMap = (Submodule.mkQ Tcom).comp W.subtype from rfl, LinearMap.ker_comp,
      Submodule.ker_mkQ]
    ext x
    exact ⟨fun hT ↦ ⟨x.2, hT⟩, fun h ↦ h.2⟩
  have hker_qMap_dim : Module.finrank (ZMod 2) (LinearMap.ker qMap) =
      Module.finrank (ZMod 2) ↥(W ⊓ Tcom) := by
    rw [hker_qMap]
    have hle_range : W ⊓ Tcom ≤ LinearMap.range W.subtype := by
      rw [Submodule.range_subtype]
      exact inf_le_left
    have hmap : ((W ⊓ Tcom).comap W.subtype).map W.subtype = W ⊓ Tcom :=
      Submodule.map_comap_eq_self hle_range
    have heq := (Submodule.equivMapOfInjective W.subtype Subtype.val_injective
      ((W ⊓ Tcom).comap W.subtype)).finrank_eq
    rwa [hmap] at heq
  have hrn_q := LinearMap.finrank_range_add_finrank_ker qMap
  have hrange_q_le : Module.finrank (ZMod 2) (LinearMap.range qMap) ≤
      Module.finrank (ZMod 2) (syzygyQuotient P 4) :=
    Submodule.finrank_le (LinearMap.range qMap)
  have hsig_mix : sigmaMixed n v e u 4 1 =
      (etaCount n v 4 2 : ℤ) - (e : ℤ) * (etaCount n v 2 1 : ℤ) + ((e + 1).choose 2 : ℤ) -
        (u : ℤ) * (v.choose 2 : ℤ) := by
    unfold sigmaMixed sigmaOV mixedTermA mixedTermB
    rw [Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    have heta00 : etaCount n v 0 0 = 1 := by simp [etaCount_def]
    have heta20 : etaCount n v 2 0 = v.choose 2 := by simp [etaCount_def]
    have hu1 : (u + 1 - 1).choose 1 = u := by simp
    have h24 : (2 : ℕ) ≤ 4 := by decide
    simp only [Nat.reduceAdd, Nat.reduceMul, h24, le_rfl, ↓reduceIte, pow_zero, one_mul,
      Nat.sub_self, Nat.choose_one_right, pow_one, neg_mul, heta00, Nat.cast_one, and_self,
      heta20, hu1, Finset.range_zero, Finset.sum_empty, add_zero]
    ring
  have hrn' : Module.finrank (ZMod 2) (LinearMap.range (mixedEvalMap hf hq)) +
      Module.finrank (ZMod 2) (LinearMap.ker (mixedEvalMap hf hq)) =
      e * etaCount n v 2 1 + u * v.choose 2 :=
    hrn.trans hdom
  have hrn_q' : Module.finrank (ZMod 2) (LinearMap.range qMap) +
      Module.finrank (ZMod 2) ↥(W ⊓ Tcom) =
      Module.finrank (ZMod 2) (LinearMap.ker (mixedEvalMap hf hq)) :=
    (congrArg₂ (· + ·) rfl hker_qMap_dim).symm.trans (hrn_q.trans hW_dim)
  have hsum_le : e * etaCount n v 2 1 + u * v.choose 2 ≤
      etaCount n v 4 2 + Module.finrank (ZMod 2) (syzygyQuotient P 4) + (e + 1).choose 2 := by
    omega
  have hsum_z : (e : ℤ) * (etaCount n v 2 1 : ℤ) + (u : ℤ) * (v.choose 2 : ℤ) ≤
      (etaCount n v 4 2 : ℤ) + (Module.finrank (ZMod 2) (syzygyQuotient P 4) : ℤ) +
        ((e + 1).choose 2 : ℤ) := by
    exact_mod_cast hsum_le
  rw [hsig_mix]
  omega

/-- Non-vacuity of the linear-independence hypothesis in `finrank_syzygyQuotient_mixed_four_one_ge`:
whenever `u ≤ binom(n - v, 2)` and `v ≤ n`, there exist `u` homogeneous quadratic polynomials in
`(S₂)_2` whose pure oil-oil projections are `𝔽₂`-linearly independent. -/
theorem exists_linearIndependent_oilOilProj {n v u : ℕ} (hv : v ≤ n)
    (hu : u ≤ (n - v).choose 2) :
    ∃ q : Fin u → GradedFieldQuotient (ZMod 2) 2 n,
      (∀ r, q r ∈ gradedComponent (ZMod 2) 2 n 2) ∧
      LinearIndependent (ZMod 2) (fun r ↦ oilOilProj n v (q r)) := by
  have hcard : (monomialSetExactOil n v 2 2).card = (n - v).choose 2 := by
    rw [card_monomialSetExactOil hv le_rfl]; simp
  rcases Function.Embedding.exists_of_card_le_finset
      (by simpa [hcard] using hu : Fintype.card (Fin u) ≤ (monomialSetExactOil n v 2 2).card) with
    ⟨emb, hemb⟩
  have hmem : ∀ r, emb r ∈ monomialSetExactOil n v 2 2 := fun r ↦
    Finset.mem_coe.mp (hemb (Set.mem_range_self r))
  refine ⟨fun r ↦ sqfreeMonomial (ZMod 2) (emb r), fun r ↦ ?_, ?_⟩
  · have hsc : (emb r).card = 2 := (mem_monomialSetExactOil.mp (hmem r)).1
    have hmem_deg := sqfreeMonomial_mem_gradedComponent (ZMod 2) (emb r)
    rwa [hsc] at hmem_deg
  · rw [Fintype.linearIndependent_iff]
    intro c hc r
    have hval := congrFun hc ⟨emb r, hmem r⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, oilOilProj, LinearMap.coe_mk,
      AddHom.coe_mk, sqfreeEquiv_apply, sqfreeCoordLinear_sqfreeMonomial, smul_eq_mul] at hval
    rw [Finset.sum_eq_single r] at hval
    · simpa using hval
    · intro r' _ hne
      have hval_ne : emb r' ≠ emb r := fun h ↦ hne (emb.injective h)
      simp [hval_ne]
    · intro habs; exact absurd (Finset.mem_univ r) habs

/-! ### Kernel verification of Examples 3.1, 3.2 (Tables 1–2) and Section 7 (Table 3) -/

private lemma sum_range_eq_list_sum {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range N, f k = ((List.range N).map f).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

/-- Discrepancy theorem for the binomial factor in `main.tex:489`: on Example 3.1
(`n = 20, v = 9, e = 25, d = 4, i = 1`), the literal printed formula gives `2921 ≠ -20`, whereas
the repaired formula `sigmaOV` gives `-20`. -/
theorem sigmaOVLiteral_discrepancy_example_3_1 :
    sigmaOVLiteral 20 9 25 4 1 = 2921 ∧ sigmaOV 20 9 25 4 1 = -20 := by
  simp only [sigmaOVLiteral, sigmaOV, etaCount_def, sum_range_eq_list_sum,
    Nat.choose_eq_fast_choose]
  decide

/-- Complete verification of Example 3.1 and Table 1 (`main.tex:496-521`):
- `semiregularRegDegree 20 25 = 5` and truncated semiregular Hilbert series coefficients
  `[1, 20, 165, 640, 420, 0]`;
- all seven entries of Table 1 (`255, 475, 640` at `d = 3` and `150, -20, 90, 420` at `d = 4`);
- `420 - (-20) = 440`, and every homogeneous OV system of `25` equations in `20` variables with
  `9` vinegar variables satisfies `firstFallDegree f ≤ 4`. -/
theorem example_3_1_verification :
    semiregularRegDegree 20 25 = 5 ∧
    (List.map (fun d ↦ PowerSeries.coeff d (truncatedSemiregularSeries 20 25))
      [0, 1, 2, 3, 4, 5] = [1, 20, 165, 640, 420, 0]) ∧
    (sigmaOV 20 9 25 3 0 = 255 ∧ sigmaOV 20 9 25 3 1 = 475 ∧ sigmaOV 20 9 25 3 2 = 640) ∧
    (sigmaOV 20 9 25 4 0 = 150 ∧ sigmaOV 20 9 25 4 1 = -20 ∧ sigmaOV 20 9 25 4 2 = 90 ∧
      sigmaOV 20 9 25 4 3 = 420) ∧
    (∀ f : Fin 25 → GradedFieldQuotient (ZMod 2) 2 20,
      (∀ l, f l ∈ oilUpToSubmodule (ZMod 2) 20 9 2 1) → firstFallDegree f ≤ 4) := by
  have hc0 : booleanSemiregularCoeff 20 25 0 = 1 := by
    simp only [booleanSemiregularCoeff_def, symBinom_eq_ite, sum_range_eq_list_sum,
      Nat.choose_eq_fast_choose]; decide
  have hc1 : booleanSemiregularCoeff 20 25 1 = 20 := by
    simp only [booleanSemiregularCoeff_def, symBinom_eq_ite, sum_range_eq_list_sum,
      Nat.choose_eq_fast_choose]; decide
  have hc2 : booleanSemiregularCoeff 20 25 2 = 165 := by
    simp only [booleanSemiregularCoeff_def, symBinom_eq_ite, sum_range_eq_list_sum,
      Nat.choose_eq_fast_choose]; decide
  have hc3 : booleanSemiregularCoeff 20 25 3 = 640 := by
    simp only [booleanSemiregularCoeff_def, symBinom_eq_ite, sum_range_eq_list_sum,
      Nat.choose_eq_fast_choose]; decide
  have hc4 : booleanSemiregularCoeff 20 25 4 = 420 := by
    simp only [booleanSemiregularCoeff_def, symBinom_eq_ite, sum_range_eq_list_sum,
      Nat.choose_eq_fast_choose]; decide
  have hc5 : booleanSemiregularCoeff 20 25 5 ≤ 0 := by
    simp only [booleanSemiregularCoeff_def, symBinom_eq_ite, sum_range_eq_list_sum,
      Nat.choose_eq_fast_choose]; decide
  have hdreg : semiregularRegDegree 20 25 = 5 := by
    rw [semiregularRegDegree_def]
    apply le_antisymm (Nat.sInf_le hc5)
    refine le_csInf ⟨5, hc5⟩ fun d hd ↦ ?_
    by_contra hlt
    have hd_le : booleanSemiregularCoeff 20 25 d ≤ 0 := hd
    interval_cases d <;> omega
  have htab :
      (sigmaOV 20 9 25 3 0 = 255 ∧ sigmaOV 20 9 25 3 1 = 475 ∧ sigmaOV 20 9 25 3 2 = 640) ∧
      (sigmaOV 20 9 25 4 0 = 150 ∧ sigmaOV 20 9 25 4 1 = -20 ∧ sigmaOV 20 9 25 4 2 = 90 ∧
        sigmaOV 20 9 25 4 3 = 420) := by
    simp only [sigmaOV, etaCount_def, sum_range_eq_list_sum, Nat.choose_eq_fast_choose]
    decide
  refine ⟨hdreg, ?_, htab.1, htab.2, fun f hf ↦ ?_⟩
  · simp [hdreg, hc0, hc1, hc2, hc3, hc4]
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hge := finrank_syzygyQuotient_four_one_ge_neg_sigmaOV (by decide : 9 ≤ 20) f hf
    rw [htab.2.2.1] at hge
    have hpos : 0 < Module.finrank (ZMod 2) (syzygyQuotient f 4) := by omega
    have hnt : Nontrivial (syzygyQuotient f 4) := Module.nontrivial_of_finrank_pos hpos
    rw [firstFallDegree_def]
    exact Nat.sInf_le hnt

/-- Complete verification of Example 3.2 and Table 2 (`main.tex:532-559`):
- `semiregularRegDegree 24 34 = 5` and truncated semiregular Hilbert series coefficients
  `[1, 24, 242, 1208, 1837, 0]`;
- all seven entries of Table 2 (`146, 632, 1448` at `d = 3` and `15, 18, 1242, 4302` at `d = 4`);
- `sigmaMixed 24 6 24 10 4 1 = -132` (`1837 - (-132) = 1969`), and every mixed system `P` with
  `𝔽₂`-linearly independent oil-oil quadratic parts satisfies `firstFallDegree P ≤ 4`. -/
theorem example_3_2_verification :
    semiregularRegDegree 24 34 = 5 ∧
    (List.map (fun d ↦ PowerSeries.coeff d (truncatedSemiregularSeries 24 34))
      [0, 1, 2, 3, 4, 5] = [1, 24, 242, 1208, 1837, 0]) ∧
    (sigmaOV 24 6 24 3 0 = 146 ∧ sigmaOV 24 6 24 3 1 = 632 ∧ sigmaOV 24 6 24 3 2 = 1448) ∧
    (sigmaOV 24 6 24 4 0 = 15 ∧ sigmaOV 24 6 24 4 1 = 18 ∧ sigmaOV 24 6 24 4 2 = 1242 ∧
      sigmaOV 24 6 24 4 3 = 4302) ∧
    sigmaMixed 24 6 24 10 4 1 = -132 ∧
    (∀ (f : Fin 24 → GradedFieldQuotient (ZMod 2) 2 24)
       (q : Fin 10 → GradedFieldQuotient (ZMod 2) 2 24),
      (∀ l, f l ∈ oilUpToSubmodule (ZMod 2) 24 6 2 1) →
      (∀ r, q r ∈ gradedComponent (ZMod 2) 2 24 2) →
      LinearIndependent (ZMod 2) (fun r ↦ oilOilProj 24 6 (q r)) →
      firstFallDegree (Fin.append f q) ≤ 4) := by
  have hc0 : booleanSemiregularCoeff 24 34 0 = 1 := by
    simp only [booleanSemiregularCoeff_def, symBinom_eq_ite, sum_range_eq_list_sum,
      Nat.choose_eq_fast_choose]; decide
  have hc1 : booleanSemiregularCoeff 24 34 1 = 24 := by
    simp only [booleanSemiregularCoeff_def, symBinom_eq_ite, sum_range_eq_list_sum,
      Nat.choose_eq_fast_choose]; decide
  have hc2 : booleanSemiregularCoeff 24 34 2 = 242 := by
    simp only [booleanSemiregularCoeff_def, symBinom_eq_ite, sum_range_eq_list_sum,
      Nat.choose_eq_fast_choose]; decide
  have hc3 : booleanSemiregularCoeff 24 34 3 = 1208 := by
    simp only [booleanSemiregularCoeff_def, symBinom_eq_ite, sum_range_eq_list_sum,
      Nat.choose_eq_fast_choose]; decide
  have hc4 : booleanSemiregularCoeff 24 34 4 = 1837 := by
    simp only [booleanSemiregularCoeff_def, symBinom_eq_ite, sum_range_eq_list_sum,
      Nat.choose_eq_fast_choose]; decide
  have hc5 : booleanSemiregularCoeff 24 34 5 ≤ 0 := by
    simp only [booleanSemiregularCoeff_def, symBinom_eq_ite, sum_range_eq_list_sum,
      Nat.choose_eq_fast_choose]; decide
  have hdreg : semiregularRegDegree 24 34 = 5 := by
    rw [semiregularRegDegree_def]
    apply le_antisymm (Nat.sInf_le hc5)
    refine le_csInf ⟨5, hc5⟩ fun d hd ↦ ?_
    by_contra hlt
    have hd_le : booleanSemiregularCoeff 24 34 d ≤ 0 := hd
    interval_cases d <;> omega
  have htab : (sigmaOV 24 6 24 3 0 = 146 ∧ sigmaOV 24 6 24 3 1 = 632 ∧
      sigmaOV 24 6 24 3 2 = 1448) ∧
      (sigmaOV 24 6 24 4 0 = 15 ∧ sigmaOV 24 6 24 4 1 = 18 ∧ sigmaOV 24 6 24 4 2 = 1242 ∧
        sigmaOV 24 6 24 4 3 = 4302) ∧
      sigmaMixed 24 6 24 10 4 1 = -132 := by
    simp only [sigmaMixed, sigmaOV, mixedTermA, mixedTermB, etaCount_def, sum_range_eq_list_sum,
      Nat.choose_eq_fast_choose]
    decide
  refine ⟨hdreg, ?_, htab.1, htab.2.1, htab.2.2, fun f q hf hq hlin ↦ ?_⟩
  · simp [hdreg, hc0, hc1, hc2, hc3, hc4]
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hge := finrank_syzygyQuotient_mixed_four_one_ge (by decide : 6 ≤ 24) f hf q hq hlin
    rw [htab.2.2] at hge
    have hpos : 0 < Module.finrank (ZMod 2) (syzygyQuotient (Fin.append f q) 4) := by omega
    rw [firstFallDegree_def]
    exact Nat.sInf_le (Module.nontrivial_of_finrank_pos hpos)

private lemma check_nonneg_below (n v e u D : ℕ)
    (h : (List.range D).all (fun d ↦
      if 3 ≤ d then
        (List.range (d - 1)).all (fun i ↦ decide (0 ≤ sigmaMixed n v e u d i))
      else true) = true) :
    ∀ d, 3 ≤ d → d < D → ∀ i ≤ d - 2, 0 ≤ sigmaMixed n v e u d i := by
  intro d hd3 hdD i hi
  have hd_mem : d ∈ List.range D := List.mem_range.mpr hdD
  have hd_ok := List.all_eq_true.mp h d hd_mem
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hd3 hnot] at hd_ok
  have hi_mem : i ∈ List.range (d - 1) := List.mem_range.mpr (by omega)
  exact of_decide_eq_true (List.all_eq_true.mp hd_ok i hi_mem)

/-- Exact verification of Table 3 (`main.tex:949, 958-962`): for all three proposed NIST security
levels (`SL1`: `n = 320, v = 24, d_fall = 12`; `SL3`: `n = 640, v = 29, d_fall = 14`; `SL5`:
`n = 1280, v = 36, d_fall = 17`, each with `u = 2n`), `olivierProposedDFall lvl` is the exact
predicted mixed first fall degree `predictedMixedFallDegree n v n (2n)`. -/
theorem predictedMixedFallDegree_olivierProposed (lvl : OlivierSecurityLevel) :
    let n := olivierProposedN lvl
    let v := olivierProposedV lvl
    let u := olivierProposedU lvl
    let dFall := olivierProposedDFall lvl
    (∃ i ≤ dFall - 2, sigmaMixed n v n u dFall i < 0) ∧
      (∀ d, 3 ≤ d → d < dFall → ∀ i ≤ d - 2, 0 ≤ sigmaMixed n v n u d i) ∧
      predictedMixedFallDegree n v n u = dFall := by
  dsimp only
  have hex_and_min :
      (∃ i ≤ olivierProposedDFall lvl - 2,
        sigmaMixed (olivierProposedN lvl) (olivierProposedV lvl) (olivierProposedN lvl)
          (olivierProposedU lvl) (olivierProposedDFall lvl) i < 0) ∧
      (∀ d, 3 ≤ d → d < olivierProposedDFall lvl → ∀ i ≤ d - 2,
        0 ≤ sigmaMixed (olivierProposedN lvl) (olivierProposedV lvl) (olivierProposedN lvl)
          (olivierProposedU lvl) d i) := by
    cases lvl with
    | sl1 =>
      simp only [olivierProposedN_sl1, olivierProposedV_sl1, olivierProposedU_apply,
        olivierProposedDFall_sl1, Nat.reduceMul]
      refine ⟨⟨1, by decide, ?_⟩, check_nonneg_below 320 24 320 640 12 ?_⟩
      · simp only [sigmaMixed, sigmaOV, mixedTermA, mixedTermB, etaCount_def,
          sum_range_eq_list_sum, Nat.choose_eq_fast_choose]
        decide
      · simp only [sigmaMixed, sigmaOV, mixedTermA, mixedTermB, etaCount_def,
          sum_range_eq_list_sum, Nat.choose_eq_fast_choose]
        decide
    | sl3 =>
      simp only [olivierProposedN_sl3, olivierProposedV_sl3, olivierProposedU_apply,
        olivierProposedDFall_sl3, Nat.reduceMul]
      refine ⟨⟨2, by decide, ?_⟩, check_nonneg_below 640 29 640 1280 14 ?_⟩
      · simp only [sigmaMixed, sigmaOV, mixedTermA, mixedTermB, etaCount_def,
          sum_range_eq_list_sum, Nat.choose_eq_fast_choose]
        decide
      · simp only [sigmaMixed, sigmaOV, mixedTermA, mixedTermB, etaCount_def,
          sum_range_eq_list_sum, Nat.choose_eq_fast_choose]
        decide
    | sl5 =>
      simp only [olivierProposedN_sl5, olivierProposedV_sl5, olivierProposedU_apply,
        olivierProposedDFall_sl5, Nat.reduceMul]
      refine ⟨⟨2, by decide, ?_⟩, check_nonneg_below 1280 36 1280 2560 17 ?_⟩
      · simp only [sigmaMixed, sigmaOV, mixedTermA, mixedTermB, etaCount_def,
          sum_range_eq_list_sum, Nat.choose_eq_fast_choose]
        decide
      · simp only [sigmaMixed, sigmaOV, mixedTermA, mixedTermB, etaCount_def,
          sum_range_eq_list_sum, Nat.choose_eq_fast_choose]
        decide
  refine ⟨hex_and_min.1, hex_and_min.2, ?_⟩
  have hd3 : 3 ≤ olivierProposedDFall lvl := by
    cases lvl <;> simp [olivierProposedDFall_sl1, olivierProposedDFall_sl3,
      olivierProposedDFall_sl5]
  unfold predictedMixedFallDegree
  let S : Set ℕ :=
    { d : ℕ | 3 ≤ d ∧ ∃ i ≤ d - 2,
      sigmaMixed (olivierProposedN lvl) (olivierProposedV lvl) (olivierProposedN lvl)
        (olivierProposedU lvl) d i < 0 }
  have hmem_d : olivierProposedDFall lvl ∈ S := ⟨hd3, hex_and_min.1⟩
  apply le_antisymm (Nat.sInf_le hmem_d)
  refine le_csInf ⟨olivierProposedDFall lvl, hmem_d⟩ fun d ⟨hd3', i, hi, hneg⟩ ↦ ?_
  by_contra hlt
  exact not_le_of_gt hneg (hex_and_min.2 d hd3' (Nat.lt_of_not_ge hlt) i hi)

end DefectFormulas

end Papers.arxiv_2405_08375

end
