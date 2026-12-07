module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Elementary
   characterization of the Galois groups of $x^{12}+ax^6+b$", arXiv:2410.00870,
   https://arxiv.org/abs/2410.00870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00870.TransitiveGroups12
public import Papers.arxiv_2410_00870.DegreeAndSquares
public import Papers.arxiv_2410_00870.QuarticSextic
public import Papers.arxiv_2410_00870.ResolventPolys

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Wreath-Product Galois Group Embedding and Radical Tower Invariants for `x^{12} + a x^6 + b`

This module formalizes the degree-`12` wreath-product Galois group embedding and radical tower
degree invariants for an irreducible rational trinomial `f(x) = x^{12} + a x^6 + b` in
`\mathbb{Q}[x]` with quartic resolvent `g_4(x) = x^4 + a x^2 + b`, sextic resolvent
`g_6(x) = x^6 + a x^3 + b`, and Cavallo cubic `r(x) = x^3 - 3bx + ab`.

## Main declarations

- `dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12`: embedding of `\mathrm{Gal}(f)` as a
  transitive subgroup `H \le C_6 \wr C_2 \le \mathrm{Perm}(\mathrm{Fin}\,12)` together with exact
  coordinate characterizations of rational square, cube, and Cavallo-cubic invariants, sextic
  resolvent projection `proj6OfWreath12`, and splitting field degree `[L : \mathbb{Q}] = 12 m_2 m_3`
  with explicit `m_2, m_3` characterizations.

## Source correspondence

Corresponds to `dodecics-v2.tex` (`arXiv:2410.00870v3`),
Sections `\label{G12a}` and `\label{G12b}`, lines 231–464.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_00870

open Polynomial Equiv Equiv.Perm MulAction
open scoped IntermediateField

/-! ### 1. Sixth/third root of unity arithmetic and radical extension degrees -/

private lemma zmod6_pow_three {F : Type*} [CommRing F] {ζ : F} (hζ : ζ ^ 2 - ζ + 1 = 0) :
    ζ ^ 3 = -1 := by linear_combination (ζ + 1) * hζ
private lemma zmod6_pow_six {F : Type*} [CommRing F] {ζ : F} (hζ : ζ ^ 2 - ζ + 1 = 0) :
    ζ ^ 6 = 1 := by linear_combination (ζ ^ 3 - 1) * zmod6_pow_three hζ
private lemma zmod6_pow_natCast {F : Type*} [CommRing F] {ζ : F} (hζ : ζ ^ 2 - ζ + 1 = 0) (n : ℕ) :
    ζ ^ (n : ZMod 6).val = ζ ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, zmod6_pow_six hζ, one_pow, one_mul]
private lemma zmod6_pow_add {F : Type*} [CommRing F] {ζ : F} (hζ : ζ ^ 2 - ζ + 1 = 0)
    (u v : ZMod 6) : ζ ^ (u + v).val = ζ ^ u.val * ζ ^ v.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs =>
    rw [← Nat.div_add_mod (u.val + v.val) 6, pow_add, pow_mul, zmod6_pow_six hζ, one_pow, one_mul]
private lemma zmod6_pow_neg {F : Type*} [CommRing F] {ζ : F} (hζ : ζ ^ 2 - ζ + 1 = 0) (u : ZMod 6) :
    ζ ^ (-u).val = (ζ ^ u.val) ^ 5 := by
  rw [show (-u : ZMod 6) = ((5 * u.val : ℕ) : ZMod 6) by fin_cases u <;> decide,
    zmod6_pow_natCast hζ, mul_comm, pow_mul]

private lemma zmod6_pow_inj {F : Type*} [Field F] [CharZero F] {ζ : F} (hζ : ζ ^ 2 - ζ + 1 = 0) :
    Function.Injective (fun u : ZMod 6 ↦ ζ ^ u.val) := by
  have h3 := zmod6_pow_three hζ; have h6 := zmod6_pow_six hζ
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0] at hζ; linear_combination hζ)
  have hne1 : ∀ d : ℕ, 1 ≤ d → d ≤ 5 → ζ ^ d ≠ 1 := fun d hd1 hd5 hd ↦ by
    interval_cases d
    · exact one_ne_zero (by linear_combination hζ - ζ * hd)
    · exact (by norm_num : (3 : F) ≠ 0) (by linear_combination (ζ + 2) * hζ - (ζ + 1) * hd)
    · exact (by norm_num : (2 : F) ≠ 0) (by linear_combination h3 - hd)
    · exact (by norm_num : (3 : F) ≠ 0)
        (by linear_combination (ζ + 2) * hζ - (ζ + 1) * h6 + (ζ + 1) * ζ ^ 2 * hd)
    · exact one_ne_zero (by linear_combination hζ - ζ * h6 + ζ ^ 2 * hd)
  have hlt : ∀ m n : ℕ, m < n → n < 6 → ζ ^ m ≠ ζ ^ n := fun m n hmn hn6 heq ↦
    hne1 (n - m) (by omega) (by omega) <| mul_left_cancel₀ (pow_ne_zero m hζ_ne) <| by
      rw [← pow_add, Nat.add_sub_of_le hmn.le, mul_one]; exact heq.symm
  intro u v huv; dsimp only at huv
  rcases lt_trichotomy u.val v.val with h | h | h
  · exact absurd huv (hlt u.val v.val h v.val_lt)
  · exact ZMod.val_injective 6 h
  · exact absurd huv.symm (hlt v.val u.val h u.val_lt)

private lemma prod_six_eq_pow_six_sub {R : Type*} [CommRing R] {ζ : R} (hζ : ζ ^ 2 - ζ + 1 = 0)
    (z c : R) : (z - c) * (z - c * ζ) * (z - c * ζ ^ 2) *
      (z - c * ζ ^ 3) * (z - c * ζ ^ 4) * (z - c * ζ ^ 5) = z ^ 6 - c ^ 6 := by
  conv_lhs => rw [show ζ ^ 2 = ζ - 1 by linear_combination hζ, zmod6_pow_three hζ,
    show ζ ^ 4 = -ζ by linear_combination (ζ ^ 2 + ζ) * hζ,
    show ζ ^ 5 = 1 - ζ by linear_combination (ζ ^ 3 + ζ ^ 2 - 1) * hζ]
  linear_combination c ^ 2 * (z ^ 2 - c ^ 2) * (-2 * z ^ 2 + c ^ 2 * (ζ ^ 2 - ζ - 1)) * hζ
private lemma prod_three_eq_pow_three_sub {R : Type*} [CommRing R] {ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (z c : R) : (z - c) * (z - c * ω) * (z - c * ω ^ 2) = z ^ 3 - c ^ 3 := by
  linear_combination (-c * z ^ 2 + c ^ 2 * z + (c ^ 2 * z - c ^ 3) * (ω - 1)) * hω

private lemma sixth_root_eq_mul_zeta_pow {F : Type*} [Field F] {ζ c z : F}
    (hζ : ζ ^ 2 - ζ + 1 = 0) (hz : z ^ 6 = c ^ 6) : ∃ u : ZMod 6, z = c * ζ ^ u.val := by
  by_contra! hne
  have hf : ∀ u : ZMod 6, z - c * ζ ^ u.val ≠ 0 := fun u ↦ sub_ne_zero.mpr (hne u)
  have h0 : z - c ≠ 0 := by simpa using hf 0
  have h1 : z - c * ζ ≠ 0 := by rw [← pow_one ζ]; exact hf 1
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) (hf 2)) (hf 3))
    (hf 4)) (hf 5) (by
      change (z - c) * (z - c * ζ) * (z - c * ζ ^ 2) * (z - c * ζ ^ 3) *
        (z - c * ζ ^ 4) * (z - c * ζ ^ 5) = 0
      rw [prod_six_eq_pow_six_sub hζ, hz, sub_self])

private lemma splits_of_splits_dvd12 {K : Type*} [Field K] {p q : K[X]}
    (hp : p.Splits) (hp0 : p ≠ 0) (hq : q ∣ p) : q.Splits := by
  rcases hq with ⟨r, rfl⟩
  exact ((Polynomial.splits_mul (left_ne_zero_of_mul hp0) (right_ne_zero_of_mul hp0)).mp hp).1
private lemma irreducible_X_sq_sub_C {K : Type*} [Field K] {c : K} (hc : ¬ IsSquare c) :
    Irreducible (X ^ 2 - C c : K[X]) := by
  have hd2 : (X ^ 2 - C c : K[X]).natDegree = 2 := by compute_degree!
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro r hr; have hr0 := (mem_roots (monic_X_pow_sub_C c (by decide)).ne_zero).mp hr
  simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr0
  exact hc ⟨r, by linear_combination -hr0⟩

private lemma adjoin_sq_eq_bot_of_isSquare {K L : Type*} [Field K] [Field L] [Algebra K L]
    {α : L} {c : K} (hα : α ^ 2 = algebraMap K L c) (hc : IsSquare c) : K⟮α⟯ = ⊥ := by
  obtain ⟨u, hu⟩ := hc; rw [eq_bot_iff, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  rcases mul_eq_zero.mp (show (α - algebraMap K L u) * (α + algebraMap K L u) = 0 by
    rw [show (α - algebraMap K L u) * (α + algebraMap K L u) = α ^ 2 - (algebraMap K L u) ^ 2 by
      ring, hα, ← map_pow, sq, hu, sub_self]) with h1 | h2
  · exact ⟨u, (sub_eq_zero.mp h1).symm⟩
  · exact ⟨-u, by rw [map_neg]; exact (add_eq_zero_iff_eq_neg.mp h2).symm⟩

private lemma finrank_adjoin_sq_root {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
    {α : L} {c : K} (hα : α ^ 2 = algebraMap K L c) :
    (IsSquare c → Module.finrank K K⟮α⟯ = 1) ∧ (¬ IsSquare c → Module.finrank K K⟮α⟯ = 2) := by
  refine ⟨fun hsq ↦ by rw [adjoin_sq_eq_bot_of_isSquare hα hsq, IntermediateField.finrank_bot],
    fun hnsq ↦ ?_⟩
  have hmon : (X ^ 2 - C c : K[X]).Monic := monic_X_pow_sub_C c (by decide)
  have haeval : aeval α (X ^ 2 - C c : K[X]) = 0 := by simp [hα]
  rw [IntermediateField.adjoin.finrank ⟨X ^ 2 - C c, hmon, haeval⟩,
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_sq_sub_C hnsq) haeval hmon).symm]
  compute_degree!

private lemma biquad_isSquare_iff {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
    {ι : L} {r : K} (hι : ι ^ 2 = algebraMap K L r) (hr : ¬ IsSquare r) (b : K) :
    (∃ y : K⟮ι⟯, y ^ 2 = algebraMap K K⟮ι⟯ b) ↔ IsSquare b ∨ IsSquare (r * b) := by
  have hmon : (X ^ 2 - C r : K[X]).Monic := monic_X_pow_sub_C r (by decide)
  have haeval : aeval ι (X ^ 2 - C r : K[X]) = 0 := by simp [hι]
  have hint : IsIntegral K ι := ⟨X ^ 2 - C r, hmon, haeval⟩
  have hmin : minpoly K ι = X ^ 2 - C r :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_sq_sub_C hr) haeval hmon).symm
  let pb := IntermediateField.adjoin.powerBasis hint
  have hpb_dim : pb.dim = 2 := by
    rw [IntermediateField.adjoin.powerBasis_dim, hmin]; compute_degree!
  have hpb_gen : (pb.gen : L) = ι :=
    congrArg Subtype.val (IntermediateField.adjoin.powerBasis_gen hint)
  have hι_not_K : ∀ u : K, ι ≠ algebraMap K L u := fun u hu ↦
    hr ⟨u, (algebraMap K L).injective (by rw [map_mul, ← sq, ← hu, hι])⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩; have hy_repr := pb.basis.sum_repr y
    rw [← (finCongr hpb_dim).symm.sum_comp, Fin.sum_univ_two] at hy_repr
    let i0 : Fin pb.dim := (finCongr hpb_dim).symm 0
    let i1 : Fin pb.dim := (finCongr hpb_dim).symm 1
    set u : K := pb.basis.repr y i0; set v : K := pb.basis.repr y i1
    have hy_val : (y : L) = algebraMap K L u + algebraMap K L v * ι := by
      have h0 : y = algebraMap K K⟮ι⟯ u * pb.basis i0 + algebraMap K K⟮ι⟯ v * pb.basis i1 := by
        rw [← Algebra.smul_def, ← Algebra.smul_def]; exact hy_repr.symm
      have h1 : (y : L) = (algebraMap K K⟮ι⟯ u : L) * (pb.basis i0 : L) +
          (algebraMap K K⟮ι⟯ v : L) * (pb.basis i1 : L) := by rw [h0]; rfl
      rw [h1, pb.basis_eq_pow, pb.basis_eq_pow, show (i0 : ℕ) = 0 from rfl,
        show (i1 : ℕ) = 1 from rfl]; simp [hpb_gen]
    have hsq_L : (y : L) ^ 2 = algebraMap K L b := by simpa using congrArg Subtype.val hy
    rw [hy_val] at hsq_L
    have hlin : algebraMap K L (u ^ 2 + r * v ^ 2 - b) + algebraMap K L (2 * u * v) * ι = 0 := by
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
      linear_combination hsq_L - (algebraMap K L v) ^ 2 * hι
    by_cases hv : v = 0
    · left; refine ⟨u, (algebraMap K L).injective ?_⟩; rw [hv] at hlin
      simp only [map_sub, map_add, map_mul, map_pow, map_zero, mul_zero, zero_mul,
        add_zero] at hlin ⊢
      linear_combination -hlin
    · by_cases hu : u = 0
      · right; refine ⟨r * v, (algebraMap K L).injective ?_⟩; rw [hu] at hlin
        simp only [map_sub, map_add, map_mul, map_pow, map_zero, mul_zero, zero_mul, add_zero]
          at hlin ⊢
        linear_combination -algebraMap K L r * hlin
      · exfalso; have h2uv : 2 * u * v ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hu) hv
        apply hι_not_K (-(u ^ 2 + r * v ^ 2 - b) / (2 * u * v))
        apply mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap K L).injective).mpr h2uv)
        rw [← map_mul, mul_div_cancel₀ _ h2uv, map_neg]; linear_combination hlin
  · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact ⟨algebraMap K K⟮ι⟯ u, by rw [← map_pow, sq, hu]⟩
    · have hr0 : r ≠ 0 := fun h0 ↦ hr ⟨0, by simp [h0]⟩
      refine ⟨algebraMap K K⟮ι⟯ (u / r) * ⟨ι, IntermediateField.mem_adjoin_simple_self K ι⟩, ?_⟩
      apply Subtype.ext; change (algebraMap K L (u / r) * ι) ^ 2 = algebraMap K L b
      rw [mul_pow, hι, map_div₀]
      have hrL : algebraMap K L r ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hr0
      field_simp [hrL]; rw [← map_pow, sq, ← hu, map_mul]

private lemma finrank_adjoin_cube_root_eq_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    {γ : L} {b : K} (hω : ∃ ω : K, ω ^ 2 + ω + 1 = 0) (hb : ∃ r : K, r ^ 3 = b)
    (hγ : γ ^ 3 = algebraMap K L b) : Module.finrank K K⟮γ⟯ = 1 := by
  obtain ⟨ω, hω_cyc⟩ := hω; obtain ⟨r, hr⟩ := hb
  have hωL : (algebraMap K L ω) ^ 2 + algebraMap K L ω + 1 = 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg (algebraMap K L) hω_cyc
  have hfac : (γ - algebraMap K L r) * (γ - algebraMap K L r * algebraMap K L ω) *
      (γ - algebraMap K L r * (algebraMap K L ω) ^ 2) = 0 := by
    rw [prod_three_eq_pow_three_sub hωL, hγ, ← map_pow, hr, sub_self]
  have hγ_mem : γ ∈ (⊥ : IntermediateField K L) := by
    rcases mul_eq_zero.mp hfac with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨r, (sub_eq_zero.mp h0).symm⟩
      · exact ⟨r * ω, by rw [map_mul]; exact (sub_eq_zero.mp h1).symm⟩
    · exact ⟨r * ω ^ 2, by rw [map_mul, map_pow]; exact (sub_eq_zero.mp h2).symm⟩
  rw [show K⟮γ⟯ = ⊥ by
    rw [eq_bot_iff, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]; exact hγ_mem,
    IntermediateField.finrank_bot]

private lemma finrank_adjoin_cube_root_cases {K L : Type*} [Field K] [Field L] [Algebra K L]
    [CharZero K] {γ : L} {b : K} (hω : ∃ ω : K, ω ^ 2 + ω + 1 = 0)
    (hγ : γ ^ 3 = algebraMap K L b) :
    Module.finrank K K⟮γ⟯ = 1 ∨ Module.finrank K K⟮γ⟯ = 3 := by
  have hmon : (X ^ 3 - C b : K[X]).Monic := monic_X_pow_sub_C b (by decide)
  have haeval : aeval γ (X ^ 3 - C b : K[X]) = 0 := by simp [hγ]
  have hint : IsIntegral K γ := ⟨X ^ 3 - C b, hmon, haeval⟩
  have hdvd : minpoly K γ ∣ X ^ 3 - C b := minpoly.dvd K γ haeval
  have hpos : 0 < (minpoly K γ).natDegree := minpoly.natDegree_pos hint
  have hd3 : (X ^ 3 - C b : K[X]).natDegree = 3 := by compute_degree!
  have hle := (Polynomial.natDegree_le_of_dvd hdvd hmon.ne_zero).trans_eq hd3
  have hfin : Module.finrank K K⟮γ⟯ = (minpoly K γ).natDegree :=
    IntermediateField.adjoin.finrank hint
  by_cases h1 : (minpoly K γ).natDegree = 1
  · exact Or.inl (hfin.trans h1)
  · by_cases h3 : (minpoly K γ).natDegree = 3
    · exact Or.inr (hfin.trans h3)
    · exfalso; rcases hdvd with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hq, h0, mul_zero])
      have hq_deg : q.natDegree = 1 := by
        rw [hq, natDegree_mul (minpoly.ne_zero hint) hq_ne] at hd3; omega
      obtain ⟨r, hr_q⟩ := Polynomial.exists_root_of_natDegree_eq_one hq_deg
      have hr_b : r ^ 3 = b := by
        have h0 := eval_eq_zero_of_dvd_of_eval_eq_zero
          (⟨minpoly K γ, by rw [hq, mul_comm]⟩ : q ∣ X ^ 3 - C b) hr_q
        simpa only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using h0
      have hone := finrank_adjoin_cube_root_eq_one hω ⟨r, hr_b⟩ hγ; omega

/-! ### 2. Permutation Galois action, parity, and even-shift conjugation helpers -/

private lemma permAction_of_roots {E : Type*} [Field E] [Algebra ℚ E] [Normal ℚ E]
    {p : ℚ[X]} {n : ℕ} [Fact ((p.map (algebraMap ℚ E)).Splits)]
    (hp_sep : p.Separable) (hp_ne : p ≠ 0) (hp_deg : p.natDegree = n)
    (r : Fin n → E) (hr_inj : Function.Injective r) (hr_aeval : ∀ i, aeval (r i) p = 0) :
    ∃ (e : p.rootSet E ≃ Fin n) (ψ : (E ≃ₐ[ℚ] E) →* Perm (Fin n)),
      (Gal.galActionHom p E).range.map e.permCongrHom.toMonoidHom = ψ.range ∧
      (∀ i : Fin n, (e.symm i : E) = r i) ∧
      ∀ (σ : E ≃ₐ[ℚ] E) (i : Fin n), r (ψ σ i) = σ (r i) := by
  let f_map : Fin n → p.rootSet E := fun i ↦ ⟨r i, (mem_rootSet_of_ne hp_ne).mpr (hr_aeval i)⟩
  have hf_inj : Function.Injective f_map := fun i j h ↦ hr_inj (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin n) = Fintype.card (p.rootSet E) := by
    rw [Fintype.card_fin, card_rootSet_eq_natDegree hp_sep Fact.out, hp_deg]
  let e : p.rootSet E ≃ Fin n :=
    (Equiv.ofBijective f_map ((Fintype.bijective_iff_injective_and_card f_map).mpr
      ⟨hf_inj, hcard⟩)).symm
  let ψ : (E ≃ₐ[ℚ] E) →* Perm (Fin n) :=
    e.permCongrHom.toMonoidHom.comp ((Gal.galActionHom p E).comp (Gal.restrict p E))
  refine ⟨e, ψ, ?_, fun _ ↦ rfl, fun σ i ↦ ?_⟩
  · rw [MonoidHom.range_comp, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr (Gal.restrict_surjective p E), Subgroup.map_top]
  · have h1 : e.symm (ψ σ i) = Gal.galActionHom p E (Gal.restrict p E σ) (e.symm i) := by
      dsimp [ψ]; simp
    exact (congrArg Subtype.val h1).trans (Gal.galActionHom_restrict p E σ (e.symm i))

private lemma wreathPerm12_val (k s : Bool) (u₀ u₁ : ZMod 6) (i : Fin 12) :
    (wreathPerm12 k s u₀ u₁ i).val = 6 * (if s then 1 - i.val / 6 else i.val / 6) +
      ((if k then (-1 : ZMod 6) else 1) * (i.val : ZMod 6) +
        if i.val / 6 = 0 then u₀ else u₁).val := rfl
private lemma wreathPerm12_eq_iff {k₁ s₁ k₂ s₂ : Bool} {u₁₀ u₁₁ u₂₀ u₂₁ : ZMod 6}
    (h : wreathPerm12 k₁ s₁ u₁₀ u₁₁ = wreathPerm12 k₂ s₂ u₂₀ u₂₁) :
    k₁ = k₂ ∧ s₁ = s₂ ∧ u₁₀ = u₂₀ ∧ u₁₁ = u₂₁ := by
  simpa using @wreathPerm12_injective (k₁, s₁, u₁₀, u₁₁) (k₂, s₂, u₂₀, u₂₁) h
private lemma wreathPerm6_val (k s : Bool) (u₀ u₁ : ZMod 3) (i : Fin 6) :
    (wreathPerm6 k s u₀ u₁ i).val = 3 * (if s then 1 - i.val / 3 else i.val / 3) +
      ((if k then (-1 : ZMod 3) else 1) * (i.val : ZMod 3) +
        if i.val / 3 = 0 then u₀ else u₁).val := rfl

private lemma zmod3_pow_add12 {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 3 = 1) (u v : ZMod 3) :
    ω ^ (u + v).val = ω ^ u.val * ω ^ v.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (u.val + v.val) 3, pow_add, pow_mul, hω, one_pow, one_mul]
private lemma zmod3_pow_two_mul12 {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 3 = 1) (u : ZMod 3) :
    ω ^ (2 * u).val = (ω ^ u.val) ^ 2 := by
  have heq : (2 * u).val + 3 * ((2 * u.val) / 3) = 2 * u.val := by fin_cases u <;> decide
  calc ω ^ (2 * u).val
      = ω ^ (2 * u).val * (ω ^ 3) ^ ((2 * u.val) / 3) := by rw [hω, one_pow, mul_one]
    _ = ω ^ ((2 * u).val + 3 * ((2 * u.val) / 3)) := by rw [← pow_mul, ← pow_add]
    _ = (ω ^ u.val) ^ 2 := by rw [heq, mul_comm, pow_mul]
private lemma zmod3_pow_neg12 {F : Type*} [CommRing F] {ω : F} (hω : ω ^ 3 = 1) (u : ZMod 3) :
    ω ^ (-u).val = (ω ^ u.val) ^ 2 := by
  rw [show (-u).val = (2 * u).val by fin_cases u <;> rfl, zmod3_pow_two_mul12 hω]

private lemma neg_one_pow_mod2 {E : Type*} [Ring E] (n : ℕ) :
    (-1 : E) ^ n = (-1 : E) ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
private lemma mul_neg_one_pow_eq_self_iff {E : Type*} [Field E] [CharZero E] {z : E}
    (hz : z ≠ 0) (n : ℕ) : z * (-1 : E) ^ n = z ↔ n % 2 = 0 := by
  rw [neg_one_pow_mod2]; rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
  · simp [h0]
  · simp only [h1, pow_one, mul_neg, mul_one, one_ne_zero, iff_false]
    exact fun heq ↦ hz ((mul_eq_zero.mp (by linear_combination -heq : (2 : E) * z = 0)).resolve_left
      (by norm_num))
private lemma neg_one_pow_eq_of_mod_eq {E : Type*} [Ring E] {m n : ℕ} (h : m % 2 = n % 2) :
    (-1 : E) ^ m = (-1 : E) ^ n := by rw [neg_one_pow_mod2 m, neg_one_pow_mod2 n, h]

private lemma isSquare_iff_forall_gal_fix {E : Type*} [Field E] [Algebra ℚ E]
    [FiniteDimensional ℚ E] [IsGalois ℚ E] {z : E} {q : ℚ} (hz : z ^ 2 = algebraMap ℚ E q) :
    IsSquare q ↔ ∀ σ : E ≃ₐ[ℚ] E, σ z = z := by
  refine ⟨fun ⟨c, hc⟩ σ ↦ ?_, fun hfix ↦ ?_⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hz, hc, map_mul, ← sq] :
        z ^ 2 = (algebraMap ℚ E c) ^ 2) with h1 | h2
    · rw [h1]; exact AlgEquiv.commutes σ c
    · rw [h2, map_neg]; congr 1; exact AlgEquiv.commutes σ c
  · have hbot : z ∈ (⊥ : IntermediateField ℚ E) := by
      rw [← IsGalois.fixedField_top, IntermediateField.mem_fixedField_iff]
      exact fun σ _ ↦ hfix σ
    obtain ⟨c, hc⟩ := hbot; change algebraMap ℚ E c = z at hc
    exact ⟨c, (algebraMap ℚ E).injective (by rw [map_mul, ← sq, hc, hz])⟩

private lemma conj_wreathPerm12_shift_left (r : ZMod 6) (k s : Bool) (v₀ v₁ : ZMod 6) :
    MulAut.conj (wreathPerm12 false false r 0) (wreathPerm12 k s v₀ v₁) =
      wreathPerm12 k s ((if k then r else -r) + v₀ + if s then 0 else r)
        (v₁ + if s then r else 0) := by
  have hinv : (wreathPerm12 false false r 0)⁻¹ = wreathPerm12 false false (-r) 0 := by
    rw [inv_eq_iff_mul_eq_one, wreathPerm12_mul]; simp [wreathPerm12_one]
  rw [MulAut.conj_apply, hinv, mul_assoc, wreathPerm12_mul, wreathPerm12_mul]
  cases k <;> cases s <;> simp

private lemma zmod6_cube_conj_mod3 {r v₀ v₁ : ZMod 6} (k s : Bool)
    (hz : ((2 * (v₀ + v₁).val : ℕ) : ZMod 6) + (if k then -r else r) = r) :
    (((if k then r else -r) + v₀ + if s then 0 else r) +
      (v₁ + if s then r else 0)).val % 3 = 0 := by
  have hz' : 2 * (v₀ + v₁) + (if k then -r else r) = r := by
    push_cast at hz; rwa [ZMod.natCast_zmod_val] at hz
  have h6 : (6 : ZMod 6) = 0 := by decide
  set u : ZMod 6 := ((if k then r else -r) + v₀ + if s then 0 else r) + (v₁ + if s then r else 0)
  have h2u : 2 * u = 0 := by
    dsimp only [u]; cases k <;> cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hz' ⊢
    · linear_combination hz'
    · linear_combination hz'
    · linear_combination hz' + r * h6
    · linear_combination hz' + r * h6
  clear_value u; clear hz hz'; fin_cases u <;> revert h2u <;> decide

private lemma zmod6_cavallo_conj_mod3 (j : ZMod 3) (k s : Bool) (v₀ v₁ : ZMod 6)
    (hj : (let c3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
           if s then c3 v₀ + 2 * c3 v₁ + 2 * (if k then -j else j)
           else 2 * c3 v₀ + c3 v₁ + (if k then -j else j)) = j) :
    (let r : ZMod 6 := -((2 * j.val : ℕ) : ZMod 6)
     ((if k then r else -r) + v₀ + if s then 0 else r) -
       (v₁ + if s then r else 0)).val % 3 = 0 := by
  let c3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
  have hcr_all : ∀ x : ZMod 3, c3 (-((2 * x.val : ℕ) : ZMod 6)) = x :=
    fun x ↦ by fin_cases x <;> rfl
  let r : ZMod 6 := -((2 * j.val : ℕ) : ZMod 6)
  have hcr : c3 r = j := hcr_all j; have h3 : (3 : ZMod 3) = 0 := by decide
  dsimp only
  set u : ZMod 6 := ((if k then r else -r) + v₀ + if s then 0 else r) - (v₁ + if s then r else 0)
  have hcu : c3 u = 0 := by
    dsimp only [u]; dsimp only at hj; simp only [map_sub, map_add]
    cases k <;> cases s <;>
      simp only [Bool.false_eq_true, ↓reduceIte, map_neg, map_zero, hcr] at hj ⊢
    · linear_combination -hj + c3 v₀ * h3
    · linear_combination hj - (c3 v₁ + j) * h3
    · linear_combination -hj + c3 v₀ * h3
    · linear_combination hj + (j - c3 v₁) * h3
  have hcast : ∀ x : ZMod 6, c3 x = ((x.val % 3 : ℕ) : ZMod 3) := fun x ↦ by fin_cases x <;> rfl
  rw [hcast] at hcu; clear_value u; clear hj hcr r; fin_cases u <;> revert hcu <;> decide

private lemma exists_rat_root_of_not_irreducible_cubic {p : ℚ[X]}
    (hmon : p.Monic) (hdeg : p.natDegree = 3) (hnot : ¬ Irreducible p) :
    ∃ ρ : ℚ, p.eval ρ = 0 := by
  have hu_deg0 : ∀ g : ℚ[X], g ≠ 0 → g.natDegree = 0 → IsUnit g := fun g hg0 hd0 ↦ by
    have hC := eq_C_of_natDegree_eq_zero hd0
    rw [hC]; exact isUnit_C.mpr (IsUnit.mk0 _ fun hc0 ↦ hg0 (by rw [hC, hc0, C_0]))
  obtain ⟨f₁, hf₁_irr, f₂, hfac⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu ↦ by have h0 := natDegree_eq_zero_of_isUnit hu; omega) hmon.ne_zero
  have hf₂_ne : f₂ ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hfac, h0, mul_zero])
  have hsum : f₁.natDegree + f₂.natDegree = 3 := by
    rw [← natDegree_mul hf₁_irr.ne_zero hf₂_ne, ← hfac, hdeg]
  have hf₁_pos : 0 < f₁.natDegree := by
    by_contra h0; exact hf₁_irr.1 (hu_deg0 f₁ hf₁_irr.ne_zero (by omega))
  have hf₂_pos : 0 < f₂.natDegree := by
    by_contra h0; exact hnot (hfac ▸ (associated_mul_unit_right f₁ f₂
      (hu_deg0 f₂ hf₂_ne (by omega))).irreducible hf₁_irr)
  by_cases hd1 : f₁.natDegree = 1
  · obtain ⟨ρ, hρ⟩ := Polynomial.exists_root_of_natDegree_eq_one hd1
    exact ⟨ρ, eval_eq_zero_of_dvd_of_eval_eq_zero ⟨f₂, hfac⟩ hρ⟩
  · obtain ⟨ρ, hρ⟩ := Polynomial.exists_root_of_natDegree_eq_one (by omega : f₂.natDegree = 1)
    exact ⟨ρ, eval_eq_zero_of_dvd_of_eval_eq_zero ⟨f₁, by rw [hfac, mul_comm]⟩ hρ⟩

private lemma cavallo_roots_injective {E : Type*} [Field E] [CharZero E] {γ₀ γ₁ ω : E}
    (hγ₀ : γ₀ ≠ 0) (hγ₁ : γ₁ ≠ 0) (hne3 : γ₀ ^ 3 ≠ γ₁ ^ 3) (hcyc : ω ^ 2 + ω + 1 = 0) :
    Function.Injective
      (fun j : ZMod 3 ↦ γ₀ ^ 2 * γ₁ * ω ^ j.val + γ₀ * γ₁ ^ 2 * ω ^ (2 * j).val) := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hcyc
  have hω_ne0 : ω ≠ 0 := fun h0 ↦ one_ne_zero (by rw [h0] at hcyc; linear_combination hcyc)
  have hω_ne1 : ω ≠ 1 := fun h1 ↦
    (by norm_num : (3 : E) ≠ 0) (by rw [h1] at hcyc; linear_combination hcyc)
  have hω_ne_sq : ω ≠ ω ^ 2 := fun h2 ↦ hω_ne1 (mul_left_cancel₀ hω_ne0 (by linear_combination -h2))
  have hω_sq_ne1 : ω ^ 2 ≠ 1 := fun h2 ↦ hω_ne1 (by linear_combination hω3 - ω * h2)
  intro j₁ j₂ hj; by_contra hne
  have hdiff : γ₀ * (ω ^ j₁.val - ω ^ j₂.val) =
      -γ₁ * (ω ^ j₁.val - ω ^ j₂.val) * (ω ^ j₁.val + ω ^ j₂.val) := by
    apply mul_left_cancel₀ (mul_ne_zero hγ₀ hγ₁); dsimp only at hj
    rw [zmod3_pow_two_mul12 hω3, zmod3_pow_two_mul12 hω3] at hj; linear_combination hj
  set m1 := j₁.val with hm1_def; set m2 := j₂.val with hm2_def
  have hm1 : m1 < 3 := j₁.val_lt; have hm2 : m2 < 3 := j₂.val_lt
  have hm_ne : m1 ≠ m2 := fun h ↦ hne (ZMod.val_injective 3 (hm1_def.symm.trans (h.trans hm2_def)))
  have hω_diff_ne : ω ^ m1 - ω ^ m2 ≠ 0 := by
    rw [sub_ne_zero]; interval_cases m1 <;> interval_cases m2
    all_goals first | exact absurd rfl hm_ne | (simp only [pow_zero, pow_one]; first
      | exact hω_ne1.symm | exact hω_sq_ne1.symm | exact hω_ne1
      | exact hω_ne_sq | exact hω_sq_ne1 | exact hω_ne_sq.symm)
  have hrel : γ₀ = -γ₁ * (ω ^ m1 + ω ^ m2) :=
    mul_left_cancel₀ hω_diff_ne (by linear_combination hdiff)
  have hc01 : (-(1 + ω)) ^ 3 = 1 := by
    rw [show -(1 + ω) = ω ^ 2 by linear_combination -hcyc, ← pow_mul, mul_comm 2 3, pow_mul, hω3,
      one_pow]
  have hc02 : (-(1 + ω ^ 2)) ^ 3 = 1 := by
    rw [show -(1 + ω ^ 2) = ω by linear_combination -hcyc, hω3]
  have hc12 : (-(ω + ω ^ 2)) ^ 3 = 1 := by
    rw [show -(ω + ω ^ 2) = 1 by linear_combination -hcyc, one_pow]
  have hsum_cube : (-(ω ^ m1 + ω ^ m2)) ^ 3 = 1 := by
    interval_cases m1 <;> interval_cases m2
    all_goals first | exact absurd rfl hm_ne | (simp only [pow_zero, pow_one]; first
      | exact hc01 | exact (by rwa [add_comm] : (-(ω + 1)) ^ 3 = 1)
      | exact hc02 | exact (by rwa [add_comm] : (-(ω ^ 2 + 1)) ^ 3 = 1)
      | exact hc12 | exact (by rwa [add_comm] : (-(ω ^ 2 + ω)) ^ 3 = 1))
  exact hne3 (by rw [hrel, show (-γ₁ * (ω ^ m1 + ω ^ m2)) ^ 3 =
    γ₁ ^ 3 * (-(ω ^ m1 + ω ^ m2)) ^ 3 by ring, hsum_cube, mul_one])

private lemma prod_fin6 {M : Type*} [CommMonoid M] (g : Fin 6 → M) :
    ∏ i : Fin 6, g i = g 0 * g 1 * g 2 * g 3 * g 4 * g 5 := by
  iterate 5 rw [Fin.prod_univ_succ]
  rw [Fin.prod_univ_one]
  change g 0 * (g 1 * (g 2 * (g 3 * (g 4 * g 5)))) = _; simp only [mul_assoc]

/-! ### 3. Radical tower degree factorization and main wreath-product theorem -/

private def radicalM2Spec (a b : ℚ) (m2 : ℕ) : Prop :=
  let P₁ := IsSquare (cavalloDiscr a b) ∨
    ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))
  let P₂ := IsSquare b ∨ IsSquare (b * (a ^ 2 - 4 * b))
  let P₃ := IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))
  (m2 = 1 ∨ m2 = 2 ∨ m2 = 4) ∧ (m2 = 1 ↔ P₁ ∧ P₂) ∧
    (m2 = 2 ↔ ¬ (P₁ ∧ P₂) ∧ (P₁ ∨ P₂ ∨ P₃)) ∧ (m2 = 4 ↔ ¬ (P₁ ∨ P₂ ∨ P₃))

private lemma splittingField_finrank_dodecic {a b : ℚ} (hirr : Irreducible (dodecicTrinomial a b))
    (E : Type*) [Field E] [CharZero E] {α₀ α₆ ζ : E}
    (hα₀_aeval : aeval α₀ (dodecicTrinomial a b) = 0)
    (hα₀_eq : α₀ ^ 12 + algebraMap ℚ E a * α₀ ^ 6 + algebraMap ℚ E b = 0)
    (hα₀_ne : α₀ ≠ 0) (hα₆_ne : α₆ ≠ 0) (hprod_six : α₀ ^ 6 * α₆ ^ 6 = algebraMap ℚ E b)
    (hζ : ζ ^ 2 - ζ + 1 = 0)
    (hroots_gen : ∀ x : E, x ∈ Algebra.adjoin ℚ
      (Set.range fun i : Fin 12 ↦ (if i.val < 6 then α₀ else α₆) * ζ ^ (i.val % 6))) :
    ∃ m2 m3 : ℕ, radicalM2Spec a b m2 ∧ (m3 = 1 ∨ m3 = 3) ∧
      (IsCube b ∨ ¬ Irreducible (cavalloCubic a b) → m3 = 1) ∧
      Module.finrank ℚ E = 12 * m2 * m3 := by
  obtain ⟨hb_ne, _, _⟩ := ne_zero_of_irreducible_dodecic hirr
  have hg₄_irr : Irreducible (quarticBiquad a b) := irreducible_quarticBiquad_of_dodecic hirr
  let ι : E := 2 * ζ - 1; let β₂ : E := (α₀ * α₆) ^ 3; let β₃ : E := (α₀ * α₆) ^ 2
  have hι_sq : ι ^ 2 = algebraMap ℚ E (-3) := by
    dsimp [ι]; simp only [map_neg, map_ofNat]; linear_combination 4 * hζ
  have hβ₂_sq : β₂ ^ 2 = algebraMap ℚ E b := by dsimp [β₂]; linear_combination hprod_six
  let K : IntermediateField ℚ E := ℚ⟮α₀⟯; let K₁ : IntermediateField K E := K⟮ι⟯
  let K' : IntermediateField K₁ E := K₁⟮β₂⟯; let K₂ : IntermediateField K' E := K'⟮β₃⟯
  have hfin_K : Module.finrank ℚ K = 12 := by
    have hint : IsIntegral ℚ α₀ := ⟨dodecicTrinomial a b, monic_dodecicTrinomial a b, hα₀_aeval⟩
    rw [IntermediateField.adjoin.finrank hint,
      (minpoly.eq_of_irreducible_of_monic hirr hα₀_aeval (monic_dodecicTrinomial a b)).symm,
      natDegree_dodecicTrinomial]
  have hK₂_top : K₂ = ⊤ := by
    let M : IntermediateField ℚ E :=
      { K₂.toSubfield with algebraMap_mem' q := K₂.algebraMap_mem (algebraMap K₁ K'
          (algebraMap K K₁ (algebraMap ℚ K q))) }
    have hα₀_M : α₀ ∈ M := K₂.algebraMap_mem (algebraMap K₁ K'
      (algebraMap K K₁ ⟨α₀, IntermediateField.mem_adjoin_simple_self ℚ α₀⟩))
    have hι_M : ι ∈ M := K₂.algebraMap_mem (algebraMap K₁ K'
      ⟨ι, IntermediateField.mem_adjoin_simple_self K ι⟩)
    have hζ_M : ζ ∈ M := by
      rw [show ζ = (ι + 1) / 2 by dsimp [ι]; ring]
      exact M.div_mem (M.add_mem hι_M M.one_mem)
        (by rw [show (2 : E) = 1 + 1 by norm_num]; exact M.add_mem M.one_mem M.one_mem)
    have hβ₂_M : β₂ ∈ M := K₂.algebraMap_mem ⟨β₂, IntermediateField.mem_adjoin_simple_self K₁ β₂⟩
    have hβ₃_M : β₃ ∈ M := IntermediateField.mem_adjoin_simple_self K' β₃
    have hα₆_M : α₆ ∈ M := by
      rw [show α₆ = β₂ / (β₃ * α₀) by dsimp [β₂, β₃]; field_simp [hα₀_ne, hα₆_ne]]
      exact M.div_mem hβ₂_M (M.mul_mem hβ₃_M hα₀_M)
    have hrng_M : (Set.range fun i : Fin 12 ↦
        (if i.val < 6 then α₀ else α₆) * ζ ^ (i.val % 6)) ⊆ (M : Set E) := by
      rintro _ ⟨i, rfl⟩; dsimp only
      exact M.mul_mem (by split_ifs <;> assumption) (pow_mem hζ_M (i.val % 6))
    rw [eq_top_iff]; intro x _
    exact (Algebra.adjoin_le (S := M.toSubalgebra) hrng_M) (hroots_gen x)
  let b_K : K := algebraMap ℚ K b; let b_K₁ : K₁ := algebraMap K K₁ b_K
  let b_K' : K' := algebraMap K₁ K' b_K₁
  have hβ₃_cube : β₃ ^ 3 = algebraMap K' E b_K' := by
    change ((α₀ * α₆) ^ 2) ^ 3 = algebraMap ℚ E b; linear_combination hprod_six
  have hω_K' : ∃ w : K', w ^ 2 + w + 1 = 0 := by
    have hζ_K₁ : ζ ∈ K₁ := by
      rw [show ζ = (ι + 1) / 2 by dsimp [ι]; ring]
      exact K₁.div_mem (K₁.add_mem (IntermediateField.mem_adjoin_simple_self K ι) K₁.one_mem)
        (by rw [show (2 : E) = 1 + 1 by norm_num]; exact K₁.add_mem K₁.one_mem K₁.one_mem)
    let w₀ : K₁ := ⟨ζ ^ 2, pow_mem hζ_K₁ 2⟩
    have hcyc : (ζ ^ 2) ^ 2 + ζ ^ 2 + 1 = 0 := by linear_combination (ζ ^ 2 + ζ + 1) * hζ
    exact ⟨algebraMap K₁ K' w₀, by
      simpa only [map_add, map_pow, map_one, map_zero] using
        congrArg (algebraMap K₁ K') (Subtype.ext hcyc : w₀ ^ 2 + w₀ + 1 = 0)⟩
  set m3 : ℕ := Module.finrank K' K₂
  have hm3_cases : m3 = 1 ∨ m3 = 3 := finrank_adjoin_cube_root_cases hω_K' hβ₃_cube
  have hm3_one : IsCube b ∨ ¬ Irreducible (cavalloCubic a b) → m3 = 1 := by
    rintro (hcb | hred)
    · rw [isCube_iff] at hcb; obtain ⟨c, hc⟩ := hcb
      refine finrank_adjoin_cube_root_eq_one hω_K'
        ⟨algebraMap K₁ K' (algebraMap K K₁ (algebraMap ℚ K c)), Subtype.ext ?_⟩ hβ₃_cube
      change (algebraMap ℚ E c) ^ 3 = algebraMap ℚ E b; rw [← map_pow, hc]
    · obtain ⟨ρ, hρ_eval⟩ := exists_rat_root_of_not_irreducible_cubic
        (monic_cavalloCubic a b) (natDegree_cavalloCubic a b) hred
      have hρ_eq : ρ ^ 3 - 3 * b * ρ + a * b = 0 := by
        rw [cavalloCubic_def] at hρ_eval; simpa using hρ_eval
      obtain ⟨_, hbr_ne⟩ := ne_sub_sq_of_irreducible_quartic (by rwa [← quarticBiquad_def]) hρ_eq
      let θ_K : K := ⟨α₀, IntermediateField.mem_adjoin_simple_self ℚ α₀⟩
      have hy_K := cavallo_cubic_root_cube_eq hb_ne hbr_ne hρ_eq (Subtype.ext hα₀_eq :
        θ_K ^ 12 + algebraMap ℚ K a * θ_K ^ 6 + algebraMap ℚ K b = 0)
      exact finrank_adjoin_cube_root_eq_one hω_K'
        ⟨algebraMap K₁ K' (algebraMap K K₁ _), by
          dsimp [b_K', b_K]; rw [← map_pow, ← map_pow, hy_K]⟩ hβ₃_cube
  let P₁ : Prop := IsSquare (cavalloDiscr a b) ∨
    ∃ sb : ℚ, sb ^ 2 = b ∧ (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))
  let P₂ : Prop := IsSquare b ∨ IsSquare (b * (a ^ 2 - 4 * b))
  let P₃ : Prop := IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))
  have hsq_K_iff : ∀ z : K, IsSquare z ↔ ∃ y : K, y ^ 2 = z :=
    fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨y, by rw [sq, ← hy]⟩, fun ⟨y, hy⟩ ↦ ⟨y, by rw [← sq, hy]⟩⟩
  have hP₁_iff : IsSquare (algebraMap ℚ K (-3)) ↔ P₁ := by
    have hnot_neg3 : ¬ IsSquare (-3 : ℚ) := by rintro ⟨q, hq⟩; nlinarith [sq_nonneg q]
    rw [hsq_K_iff, isSquare_adjoin_dodecic_iff hirr hα₀_aeval hnot_neg3,
      show (-3 : ℚ) * (a ^ 2 - 4 * b) = cavalloDiscr a b by rw [cavalloDiscr_def]; ring]
    refine or_congr Iff.rfl (exists_congr fun sb ↦ and_congr_right fun _ ↦ ?_)
    rw [show (-3 : ℚ) * (-a + 2 * sb) = 3 * (a - 2 * sb) by ring,
      show (-3 : ℚ) * (-a - 2 * sb) = 3 * (a + 2 * sb) by ring, or_comm]
  have hP₂_iff : IsSquare b_K ↔ P₂ := by
    by_cases hbsq : IsSquare b
    · exact ⟨fun _ ↦ Or.inl hbsq, fun _ ↦ by
        obtain ⟨u, hu⟩ := hbsq; exact ⟨algebraMap ℚ K u, by dsimp [b_K]; rw [← map_mul, ← hu]⟩⟩
    · rw [hsq_K_iff]; dsimp [b_K]; rw [isSquare_adjoin_dodecic_iff hirr hα₀_aeval hbsq]
      exact ⟨fun h ↦ h.elim Or.inr (fun ⟨sb, hsb, _⟩ ↦
          absurd ⟨sb, by linear_combination -hsb⟩ hbsq),
        fun h ↦ h.elim (fun hb' ↦ absurd hb' hbsq) Or.inl⟩
  have hP₃_iff_of_not_P₁ : ¬ P₁ → (IsSquare (algebraMap ℚ K (-3) * b_K) ↔ P₃) := by
    intro hnP₁; rw [← map_mul]
    by_cases hm3b : IsSquare (-3 * b)
    · exact ⟨fun _ ↦ Or.inl hm3b, fun _ ↦ by
        obtain ⟨u, hu⟩ := hm3b; exact ⟨algebraMap ℚ K u, by rw [← map_mul, ← hu]⟩⟩
    · rw [hsq_K_iff, isSquare_adjoin_dodecic_iff hirr hα₀_aeval hm3b,
        show (-3 * b) * (a ^ 2 - 4 * b) = 3 * b * (4 * b - a ^ 2) by ring]
      refine ⟨?_, fun h ↦ h.elim (fun h0 ↦ absurd h0 hm3b) Or.inl⟩
      rintro (h1 | ⟨sb, hsb, hpm⟩)
      · exact Or.inr h1
      · exfalso; apply hnP₁; right
        have hsb_ne : sb ≠ 0 := fun h0 ↦ hb_ne (by rw [← hsb, h0, sq, zero_mul])
        refine ⟨sb, hsb, ?_⟩; rcases hpm with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact Or.inr ⟨u / sb, by
            field_simp [hsb_ne]; linear_combination hu + 3 * (a - 2 * sb) * hsb⟩
        · exact Or.inl ⟨u / sb, by
            field_simp [hsb_ne]; linear_combination hu + 3 * (a + 2 * sb) * hsb⟩
  set m2 : ℕ := Module.finrank K K₁ * Module.finrank K₁ K'
  have hι_K : ι ^ 2 = algebraMap K E (algebraMap ℚ K (-3)) := hι_sq
  have hβ₂_K₁ : β₂ ^ 2 = algebraMap K₁ E b_K₁ := hβ₂_sq
  have hm2_trich : (m2 = 1 ∧ (P₁ ∧ P₂)) ∨
      (m2 = 2 ∧ ¬ (P₁ ∧ P₂) ∧ (P₁ ∨ P₂ ∨ P₃)) ∨ (m2 = 4 ∧ ¬ (P₁ ∨ P₂ ∨ P₃)) := by
    by_cases h1 : IsSquare (algebraMap ℚ K (-3))
    · have hp1 : P₁ := hP₁_iff.mp h1; have hK₁_bot : K₁ = ⊥ := adjoin_sq_eq_bot_of_isSquare hι_K h1
      have hb_K₁_iff : IsSquare b_K₁ ↔ P₂ := by
        rw [← hP₂_iff]; refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨v, hv⟩ ↦
          ⟨algebraMap K K₁ v, by dsimp [b_K₁]; rw [← map_mul, ← hv]⟩⟩
        obtain ⟨v, hv⟩ : (w : E) ∈ (⊥ : IntermediateField K E) := by rw [← hK₁_bot]; exact w.2
        change algebraMap K E v = ↑w at hv
        exact ⟨v, (algebraMap K E).injective (by rw [map_mul, hv]; exact congrArg Subtype.val hw)⟩
      have hf1 := (finrank_adjoin_sq_root hι_K).1 h1; by_cases h2 : IsSquare b_K₁
      · exact Or.inl ⟨by dsimp [m2]; rw [hf1, (finrank_adjoin_sq_root hβ₂_K₁).1 h2],
          hp1, hb_K₁_iff.mp h2⟩
      · exact Or.inr (Or.inl ⟨by dsimp [m2]; rw [hf1, (finrank_adjoin_sq_root hβ₂_K₁).2 h2],
          fun ⟨_, hp2⟩ ↦ h2 (hb_K₁_iff.mpr hp2), Or.inl hp1⟩)
    · have hnp1 : ¬ P₁ := mt hP₁_iff.mpr h1
      have hb_K₁_iff : IsSquare b_K₁ ↔ P₂ ∨ P₃ := by
        have heq_sq : IsSquare b_K₁ ↔ ∃ y : K₁, y ^ 2 = algebraMap K K₁ b_K :=
          ⟨fun ⟨y, hy⟩ ↦ ⟨y, by rw [sq, ← hy]⟩, fun ⟨y, hy⟩ ↦ ⟨y, by rw [← sq, hy]⟩⟩
        rw [heq_sq, biquad_isSquare_iff hι_K h1 b_K, hP₂_iff, hP₃_iff_of_not_P₁ hnp1]
      have hf1 := (finrank_adjoin_sq_root hι_K).2 h1; by_cases h2 : IsSquare b_K₁
      · exact Or.inr (Or.inl ⟨by dsimp [m2]; rw [hf1, (finrank_adjoin_sq_root hβ₂_K₁).1 h2],
          fun ⟨hp1, _⟩ ↦ hnp1 hp1, Or.inr (hb_K₁_iff.mp h2)⟩)
      · exact Or.inr (Or.inr ⟨by dsimp [m2]; rw [hf1, (finrank_adjoin_sq_root hβ₂_K₁).2 h2],
          fun h123 ↦ h123.elim hnp1 (fun h23 ↦ h2 (hb_K₁_iff.mpr h23))⟩)
  have hm2_spec : radicalM2Spec a b m2 := by
    dsimp only [radicalM2Spec]; change (m2 = 1 ∨ m2 = 2 ∨ m2 = 4) ∧ (m2 = 1 ↔ P₁ ∧ P₂) ∧
      (m2 = 2 ↔ ¬ (P₁ ∧ P₂) ∧ (P₁ ∨ P₂ ∨ P₃)) ∧ (m2 = 4 ↔ ¬ (P₁ ∨ P₂ ∨ P₃))
    rcases hm2_trich with ⟨h, hp⟩ | ⟨h, hnp, hp⟩ | ⟨h, hnp⟩
    · rw [h]; exact ⟨by decide, by simp [hp], by simp [hp], by simp [hp.1]⟩
    · rw [h]; exact ⟨by decide, by simp [hnp], by simp [hnp, hp], by simp [hp]⟩
    · rw [h]; exact ⟨by decide,
        ⟨fun h41 ↦ absurd h41 (by decide), fun ⟨h1, _⟩ ↦ absurd (Or.inl h1) hnp⟩,
        ⟨fun h42 ↦ absurd h42 (by decide), fun ⟨_, h123⟩ ↦ absurd h123 hnp⟩, by simp [hnp]⟩
  have hfin_K'_E : Module.finrank K' E = m3 := by
    dsimp [m3]; rw [hK₂_top]
    exact (LinearEquiv.finrank_eq
      (IntermediateField.topEquiv (F := K') (E := E)).toLinearEquiv).symm
  have := Module.Free.of_divisionRing ℚ K; have := Module.Free.of_divisionRing K K₁
  have := Module.Free.of_divisionRing K₁ K'; have := Module.Free.of_divisionRing K' E
  have := Module.Free.of_divisionRing K₁ E; have := Module.Free.of_divisionRing K E
  have hfin_E : Module.finrank ℚ E = 12 * m2 * m3 := by
    rw [← Module.finrank_mul_finrank ℚ K E, ← Module.finrank_mul_finrank K K₁ E,
      ← Module.finrank_mul_finrank K₁ K' E, hfin_K, hfin_K'_E]; dsimp [m2]; ring
  exact ⟨m2, m3, hm2_spec, hm3_cases, hm3_one, hfin_E⟩

/-- Wreath-product Galois group embedding and radical tower invariant characterization: for an
irreducible rational trinomial `f(x) = x^{12} + a x^6 + b \in \mathbb{Q}[x]`, there exists a
transitive subgroup `H \le \mathrm{wreathGroup12} \le \mathrm{Perm}(\mathrm{Fin}\,12)` realizing
`(dodecicTrinomial a b).HasPermGaloisGroup H` whose wreath coordinates encode all rational square,
cube, and Cavallo-cubic conditions, whose image under `proj6OfWreath12` realizes the permutation
Galois group of `sexticTrinomial a b`, and whose cardinality factors as `12 m_2 m_3`. -/
theorem dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12 {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    ∃ H : Subgroup (Perm (Fin 12)),
      (dodecicTrinomial a b).HasPermGaloisGroup H ∧ H ≤ wreathGroup12 ∧
      IsPretransitive H (Fin 12) ∧
      (sexticTrinomial a b).HasPermGaloisGroup
        ((H.subgroupOf wreathGroup12).map proj6OfWreath12) ∧
      (IsSquare b ↔ ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → (u₀ + u₁).val % 2 = 0) ∧
      (IsSquare (b * (a ^ 2 - 4 * b)) ↔
        ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → (u₀ + u₁).val % 2 = s.toNat) ∧
      (IsSquare (-3 * b) ↔
        ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → (u₀ + u₁).val % 2 = k.toNat) ∧
      (IsSquare (3 * b * (4 * b - a ^ 2)) ↔
        ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → (u₀ + u₁).val % 2 = (xor s k).toNat) ∧
      (IsSquare (cavalloDiscr a b) ↔ ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → k = s) ∧
      (∀ sb : ℚ, sb ^ 2 = b →
        (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)) ↔
          (∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → u₀.val % 2 = (xor s k).toNat) ∨
          (∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → u₀.val % 2 = k.toNat))) ∧
      (IsCube b → ∃ r : ZMod 6, r.val % 2 = 0 ∧ ∀ k s u₀ u₁,
        wreathPerm12 k s u₀ u₁ ∈ H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom →
          (u₀ + u₁).val % 3 = 0) ∧
      (¬ Irreducible (cavalloCubic a b) → ∃ r : ZMod 6, r.val % 2 = 0 ∧ ∀ k s u₀ u₁,
        wreathPerm12 k s u₀ u₁ ∈ H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom →
          (u₀ - u₁).val % 3 = 0) ∧
      ∃ m2 m3 : ℕ,
        (m2 = 1 ∨ m2 = 2 ∨ m2 = 4) ∧
        (m2 = 1 ↔ (IsSquare (cavalloDiscr a b) ∨ ∃ sb : ℚ, sb ^ 2 = b ∧
            (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) ∧
          (IsSquare b ∨ IsSquare (b * (a ^ 2 - 4 * b)))) ∧
        (m2 = 2 ↔ ¬ ((IsSquare (cavalloDiscr a b) ∨ ∃ sb : ℚ, sb ^ 2 = b ∧
              (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) ∧
            (IsSquare b ∨ IsSquare (b * (a ^ 2 - 4 * b)))) ∧
          ((IsSquare (cavalloDiscr a b) ∨ ∃ sb : ℚ, sb ^ 2 = b ∧
              (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) ∨
            (IsSquare b ∨ IsSquare (b * (a ^ 2 - 4 * b))) ∨
            (IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))))) ∧
        (m2 = 4 ↔ ¬ ((IsSquare (cavalloDiscr a b) ∨ ∃ sb : ℚ, sb ^ 2 = b ∧
              (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)))) ∨
            (IsSquare b ∨ IsSquare (b * (a ^ 2 - 4 * b))) ∨
            (IsSquare (-3 * b) ∨ IsSquare (3 * b * (4 * b - a ^ 2))))) ∧
        (m3 = 1 ∨ m3 = 3) ∧
        (IsCube b ∨ ¬ Irreducible (cavalloCubic a b) → m3 = 1) ∧
        (9 ∣ Nat.card H → m3 = 3) ∧ Nat.card H = 12 * m2 * m3 := by
  classical
  let f : ℚ[X] := dodecicTrinomial a b; let g₆ : ℚ[X] := sexticTrinomial a b
  let E := f.SplittingField; have hf_sep : f.Separable := hirr.separable
  have hf_mon := monic_dodecicTrinomial a b; have hf_deg := natDegree_dodecicTrinomial a b
  have hg₆_irr := irreducible_sexticTrinomial_of_dodecic hirr; have hg₆_sep := hg₆_irr.separable
  have hg₆_mon := monic_sexticTrinomial a b; have hg₆_deg := natDegree_sexticTrinomial a b
  obtain ⟨hb_ne, hd_ne, _⟩ := ne_zero_of_irreducible_dodecic hirr
  have hsplits : (f.map (algebraMap ℚ E)).Splits := SplittingField.splits f
  have : Fact ((f.map (algebraMap ℚ E)).Splits) := ⟨hsplits⟩
  have hfE_mon := hf_mon.map (algebraMap ℚ E)
  have hfE_deg : (f.map (algebraMap ℚ E)).natDegree = 12 := by rw [natDegree_map, hf_deg]
  obtain ⟨α₀, hα₀⟩ := hsplits.exists_eval_eq_zero
    (by rw [degree_eq_natDegree hfE_mon.ne_zero, hfE_deg]; exact Nat.cast_ne_zero.mpr (by decide))
  have hα₀_aeval : aeval α₀ f = 0 := by simpa [aeval_def, eval_map] using hα₀
  have hα₀_eq : α₀ ^ 12 + algebraMap ℚ E a * α₀ ^ 6 + algebraMap ℚ E b = 0 := by
    have h0 := hα₀_aeval; dsimp [f] at h0; rw [dodecicTrinomial_def] at h0; simpa using h0
  have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ hb_ne ((algebraMap ℚ E).injective
    (by rw [h0] at hα₀_eq; simpa using hα₀_eq))
  have hfE_fac : f.map (algebraMap ℚ E) =
      (X ^ 6 - C (α₀ ^ 6)) * (X ^ 6 - C (-algebraMap ℚ E a - α₀ ^ 6)) := by
    dsimp [f]; rw [dodecicTrinomial_def]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_C]
    rw [← (show C (α₀ ^ 6) * C (-algebraMap ℚ E a - α₀ ^ 6) = C (algebraMap ℚ E b) by
      rw [← C_mul]; congr 1; linear_combination -hα₀_eq)]
    simp only [map_neg, map_sub]; ring
  have hsplits_c2 : (X ^ 6 - C (-algebraMap ℚ E a - α₀ ^ 6) : E[X]).Splits :=
    splits_of_splits_dvd12 hsplits hfE_mon.ne_zero ⟨X ^ 6 - C (α₀ ^ 6), by rw [hfE_fac]; ring⟩
  obtain ⟨α₆, hα₆⟩ := hsplits_c2.exists_eval_eq_zero (by
    have hd6 : (X ^ 6 - C (-algebraMap ℚ E a - α₀ ^ 6) : E[X]).natDegree = 6 := by compute_degree!
    rw [degree_eq_natDegree (monic_X_pow_sub_C _ (by decide)).ne_zero, hd6]
    exact Nat.cast_ne_zero.mpr (by decide))
  have hα₆_six : α₆ ^ 6 = -algebraMap ℚ E a - α₀ ^ 6 := by
    simpa [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hα₆
  have hsum_six : α₀ ^ 6 + α₆ ^ 6 = -algebraMap ℚ E a := by linear_combination hα₆_six
  have hprod_six : α₀ ^ 6 * α₆ ^ 6 = algebraMap ℚ E b := by
    linear_combination α₀ ^ 6 * hα₆_six - hα₀_eq
  have hα₆_ne : α₆ ≠ 0 := fun h0 ↦ hb_ne ((algebraMap ℚ E).injective
    (by rw [h0] at hprod_six; simpa using hprod_six.symm))
  have hdiff_sq : (α₀ ^ 6 - α₆ ^ 6) ^ 2 = algebraMap ℚ E (a ^ 2 - 4 * b) := by
    simp only [map_sub, map_pow, map_mul, map_ofNat]
    linear_combination (α₀ ^ 6 + α₆ ^ 6 - algebraMap ℚ E a) * hsum_six - 4 * hprod_six
  have hα₀_ne_α₆ : α₀ ^ 6 ≠ α₆ ^ 6 := fun heq ↦ hd_ne ((algebraMap ℚ E).injective
    (by rw [← hdiff_sq, heq, sub_self, zero_pow (by decide : 2 ≠ 0), map_zero]))
  have hsplits_c1 : (X ^ 6 - C (α₀ ^ 6) : E[X]).Splits :=
    splits_of_splits_dvd12 hsplits hfE_mon.ne_zero ⟨_, hfE_fac⟩
  have hsplits_cyc : (X ^ 2 - C α₀ * X + C (α₀ ^ 2) : E[X]).Splits :=
    splits_of_splits_dvd12 hsplits_c1 (monic_X_pow_sub_C _ (by decide)).ne_zero
      ⟨X ^ 4 + C α₀ * X ^ 3 - C (α₀ ^ 3) * X - C (α₀ ^ 4), by simp only [map_pow]; ring⟩
  obtain ⟨β₁, hβ₁⟩ := hsplits_cyc.exists_eval_eq_zero (by
    have hd2 : (X ^ 2 - C α₀ * X + C (α₀ ^ 2) : E[X]).natDegree = 2 := by compute_degree!
    rw [degree_eq_natDegree (fun h0 ↦ by rw [h0] at hd2; simp at hd2), hd2]
    exact Nat.cast_ne_zero.mpr (by decide))
  let ζ : E := β₁ / α₀; let ω : E := ζ ^ 2; let c3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
  have hζ : ζ ^ 2 - ζ + 1 = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hα₀_ne)
    calc (ζ ^ 2 - ζ + 1) * α₀ ^ 2 = (ζ * α₀) ^ 2 - α₀ * (ζ * α₀) + α₀ ^ 2 := by ring
      _ = 0 * α₀ ^ 2 := by dsimp [ζ]; rw [div_mul_cancel₀ _ hα₀_ne]; simpa using hβ₁
  have hζ3 : ζ ^ 3 = -1 := zmod6_pow_three hζ; have hζ6 : ζ ^ 6 = 1 := zmod6_pow_six hζ
  have hζ5 : ζ ^ 5 = 1 - ζ := by linear_combination (ζ ^ 3 + ζ ^ 2 - 1) * hζ
  have hζ_inj : Function.Injective (fun u : ZMod 6 ↦ ζ ^ u.val) := zmod6_pow_inj hζ
  have hω_cyc : ω ^ 2 + ω + 1 = 0 := by dsimp [ω]; linear_combination (ζ ^ 2 + ζ + 1) * hζ
  have hω_cube : ω ^ 3 = 1 := by dsimp [ω]; rw [← pow_mul]; exact hζ6
  have hω_ne : ω ≠ 1 := fun h ↦ absurd (hζ_inj
    (show ζ ^ (2 : ZMod 6).val = ζ ^ (0 : ZMod 6).val by
      rw [show (2 : ZMod 6).val = 2 by decide, ZMod.val_zero, pow_zero]; exact h)) (by decide)
  have hω_c3 : ∀ u : ZMod 6, (ζ ^ u.val) ^ 2 = ω ^ (c3 u).val := fun u ↦ by
    dsimp [ω]; rw [← pow_mul, mul_comm, pow_mul, show (c3 u).val = u.val % 3 by fin_cases u <;> rfl]
    conv_lhs => rw [← Nat.div_add_mod u.val 3, pow_add, pow_mul, hω_cube, one_pow, one_mul]
  let r₁₂ : Fin 12 → E := fun i ↦ (if i.val < 6 then α₀ else α₆) * ζ ^ (i.val % 6)
  have hr₁₂_pow6 : ∀ i : Fin 12, (r₁₂ i) ^ 6 = if i.val < 6 then α₀ ^ 6 else α₆ ^ 6 := fun i ↦ by
    dsimp [r₁₂]; rw [mul_pow, ← pow_mul, mul_comm (i.val % 6) 6, pow_mul, hζ6, one_pow, mul_one]
    split_ifs <;> rfl
  have hr₁₂_inj : Function.Injective r₁₂ := fun i j hij ↦ by
    have h6 : (r₁₂ i) ^ 6 = (r₁₂ j) ^ 6 := congrArg (· ^ 6) hij
    rw [hr₁₂_pow6, hr₁₂_pow6] at h6
    have hblk : i.val < 6 ↔ j.val < 6 := by
      by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6
      · exact ⟨fun _ ↦ hj, fun _ ↦ hi⟩
      · simp only [hi, hj, ↓reduceIte] at h6; exact absurd h6 hα₀_ne_α₆
      · simp only [hi, hj, ↓reduceIte] at h6; exact absurd h6.symm hα₀_ne_α₆
      · exact ⟨fun h ↦ absurd h hi, fun h ↦ absurd h hj⟩
    have hpow : ζ ^ (i.val : ZMod 6).val = ζ ^ (j.val : ZMod 6).val := by
      rw [ZMod.val_natCast, ZMod.val_natCast]
      apply mul_left_cancel₀ (show (if i.val < 6 then α₀ else α₆) ≠ 0 by split_ifs <;> assumption)
      convert hij using 2; by_cases hi : i.val < 6 <;>
        [simp [hi, hblk.mp hi]; simp [hi, mt hblk.mpr hi]]
    have hmod : i.val % 6 = j.val % 6 := by
      simpa [ZMod.val_natCast] using congrArg ZMod.val (hζ_inj hpow)
    ext; omega
  have hr₁₂_aeval : ∀ i : Fin 12, aeval (r₁₂ i) f = 0 := fun i ↦ by
    dsimp [f]; rw [dodecicTrinomial_def]; simp only [map_add, map_pow, map_mul, aeval_X, aeval_C]
    rw [show (r₁₂ i) ^ 12 = ((r₁₂ i) ^ 6) ^ 2 by ring, hr₁₂_pow6]
    by_cases hi : i.val < 6 <;> simp only [hi, ↓reduceIte]
    · linear_combination hα₀_eq
    · linear_combination α₆ ^ 6 * hsum_six - hprod_six
  obtain ⟨e₁₂, ψ₁₂, hrange₁₂, he₁₂_symm, hact₁₂⟩ :=
    permAction_of_roots hf_sep hf_mon.ne_zero hf_deg r₁₂ hr₁₂_inj hr₁₂_aeval
  let H : Subgroup (Perm (Fin 12)) := ψ₁₂.range
  have hperm_gal : f.HasPermGaloisGroup H := Polynomial.HasPermGaloisGroup.mk hf_sep e₁₂ hrange₁₂
  have hw12_mem : ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ wreathGroup12 :=
    fun k s u₀ u₁ ↦ ⟨k, s, u₀, u₁, rfl⟩
  have hσ_coord : ∀ σ : E ≃ₐ[ℚ] E, ∃ k s u₀ u₁,
      ψ₁₂ σ = wreathPerm12 k s u₀ u₁ ∧ σ ζ = (if k then ζ ^ 5 else ζ) ∧
      σ α₀ = (if s then α₆ else α₀) * ζ ^ u₀.val ∧
      σ α₆ = (if s then α₀ else α₆) * ζ ^ u₁.val := by
    intro σ
    have hσζ_cyc : (σ ζ) ^ 2 - σ ζ + 1 = 0 := by
      simpa only [map_sub, map_add, map_pow, map_one, map_zero] using congrArg σ hζ
    obtain ⟨k, hσζ⟩ : ∃ k : Bool, σ ζ = if k then ζ ^ 5 else ζ := by
      rcases mul_eq_zero.mp (show (σ ζ - ζ) * (σ ζ - ζ ^ 5) = 0 by
        rw [hζ5]; linear_combination hσζ_cyc - hζ) with h1 | h2
      · exact ⟨false, sub_eq_zero.mp h1⟩
      · exact ⟨true, sub_eq_zero.mp h2⟩
    obtain ⟨s, hσα₀_c⟩ : ∃ s : Bool, (σ α₀) ^ 6 = if s then α₆ ^ 6 else α₀ ^ 6 := by
      have h := congrArg σ hα₀_eq
      simp only [map_add, map_pow, map_mul, AlgEquiv.commutes, map_zero] at h
      rcases mul_eq_zero.mp (show ((σ α₀) ^ 6 - α₀ ^ 6) * ((σ α₀) ^ 6 - α₆ ^ 6) = 0 by
        linear_combination h - (σ α₀) ^ 6 * hsum_six + hprod_six) with h1 | h2
      · exact ⟨false, sub_eq_zero.mp h1⟩
      · exact ⟨true, sub_eq_zero.mp h2⟩
    have hσα₆_c : (σ α₆) ^ 6 = if s then α₀ ^ 6 else α₆ ^ 6 := by
      have hsum' : (σ α₀) ^ 6 + (σ α₆) ^ 6 = -algebraMap ℚ E a := by
        simpa only [map_add, map_pow, map_neg, AlgEquiv.commutes] using congrArg σ hsum_six
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hσα₀_c ⊢ <;>
        linear_combination hsum' - hσα₀_c - hsum_six
    obtain ⟨u₀, hu₀⟩ := sixth_root_eq_mul_zeta_pow hζ (z := σ α₀) (c := if s then α₆ else α₀)
      (by cases s <;> simp [hσα₀_c])
    obtain ⟨u₁, hu₁⟩ := sixth_root_eq_mul_zeta_pow hζ (z := σ α₆) (c := if s then α₀ else α₆)
      (by cases s <;> simp [hσα₆_c])
    refine ⟨k, s, u₀, u₁, Perm.ext fun i ↦ hr₁₂_inj (Eq.symm ?_), hσζ, hu₀, hu₁⟩
    rw [hact₁₂ σ i]; dsimp only [r₁₂]; rw [wreathPerm12_val, map_mul, map_pow]
    set j' : ZMod 6 := (if k then (-1 : ZMod 6) else 1) * (i.val : ZMod 6) +
      if i.val / 6 = 0 then u₀ else u₁
    have hj'_lt : j'.val < 6 := j'.val_lt; have hi_lt : i.val < 12 := i.isLt
    change (if 6 * (if s then 1 - i.val / 6 else i.val / 6) + j'.val < 6 then α₀ else α₆) *
      ζ ^ ((6 * (if s then 1 - i.val / 6 else i.val / 6) + j'.val) % 6) = _
    have hmod_w : (6 * (if s then 1 - i.val / 6 else i.val / 6) + j'.val) % 6 = j'.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj'_lt]
    have hcond : (if 6 * (if s then 1 - i.val / 6 else i.val / 6) + j'.val < 6 then α₀ else α₆) =
        if (if s then ¬ i.val < 6 else i.val < 6) then α₀ else α₆ :=
      if_ctx_congr (by cases s <;> simp <;> omega) (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hζ_i : (σ ζ) ^ (i.val % 6) =
        ζ ^ ((if k then (-1 : ZMod 6) else 1) * (i.val : ZMod 6)).val := by
      rw [hσζ, ← ZMod.val_natCast 6 i.val]; cases k; · simp
      · simp only [↓reduceIte, neg_mul, one_mul, zmod6_pow_neg hζ]; ring
    rw [hcond, hmod_w, hζ_i]; dsimp only [j']; rw [zmod6_pow_add hζ]
    by_cases hi : i.val < 6
    · have hdiv0 : i.val / 6 = 0 := by omega
      cases s <;> simp [hi, hdiv0, hu₀] <;> ring
    · have hdiv1 : i.val / 6 ≠ 0 := by omega
      cases s <;> simp [hi, hdiv1, hu₁] <;> ring
  have hH_le : H ≤ wreathGroup12 := by
    rintro _ ⟨σ, rfl⟩; obtain ⟨k, s, u₀, u₁, heq, _, _, _⟩ := hσ_coord σ; exact ⟨k, s, u₀, u₁, heq⟩
  have hH_trans : IsPretransitive H (Fin 12) :=
    (hperm_gal.irreducible_iff (by decide : 0 < 12)).mp hirr
  have hH_coord_mem : ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H ↔
      ∃ σ : E ≃ₐ[ℚ] E, ψ₁₂ σ = wreathPerm12 k s u₀ u₁ ∧ σ ζ = (if k then ζ ^ 5 else ζ) ∧
        σ α₀ = (if s then α₆ else α₀) * ζ ^ u₀.val ∧
        σ α₆ = (if s then α₀ else α₆) * ζ ^ u₁.val := fun k s u₀ u₁ ↦ by
    refine ⟨fun ⟨σ, hσ_eq⟩ ↦ ?_, fun ⟨σ, hσ_eq, _, _, _⟩ ↦ ⟨σ, hσ_eq⟩⟩
    obtain ⟨k', s', u₀', u₁', heq, hσζ, hu₀, hu₁⟩ := hσ_coord σ
    obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm12_eq_iff (heq.symm.trans hσ_eq)
    exact ⟨σ, hσ_eq, hσζ, hu₀, hu₁⟩
  have hσ_ω_sq : ∀ (σ : E ≃ₐ[ℚ] E) k s u₀ u₁, ψ₁₂ σ = wreathPerm12 k s u₀ u₁ →
      σ ω = (if k then ω ^ 2 else ω) ∧
      σ (α₀ ^ 2) = (if s then α₆ ^ 2 else α₀ ^ 2) * ω ^ (c3 u₀).val ∧
      σ (α₆ ^ 2) = (if s then α₀ ^ 2 else α₆ ^ 2) * ω ^ (c3 u₁).val := by
    intro σ k s u₀ u₁ heq; obtain ⟨k', s', u₀', u₁', heq', hσζ', hu₀', hu₁'⟩ := hσ_coord σ
    obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm12_eq_iff (heq'.symm.trans heq)
    refine ⟨?_, by rw [map_pow, hu₀', mul_pow, hω_c3]; cases s' <;> simp,
      by rw [map_pow, hu₁', mul_pow, hω_c3]; cases s' <;> simp⟩
    dsimp [ω]; rw [map_pow, hσζ']; cases k'; · rfl
    · calc (ζ ^ 5) ^ 2 = ζ ^ 6 * (ζ ^ 2) ^ 2 := by ring
        _ = (ζ ^ 2) ^ 2 := by rw [hζ6, one_mul]
  have hperm_g₆ : g₆.HasPermGaloisGroup
      ((H.subgroupOf wreathGroup12).map proj6OfWreath12) := by
    let r₆ : Fin 6 → E := fun j ↦ (if j.val < 3 then α₀ ^ 2 else α₆ ^ 2) * ω ^ (j.val % 3)
    have hr₆_pow3 : ∀ j : Fin 6, (r₆ j) ^ 3 = if j.val < 3 then α₀ ^ 6 else α₆ ^ 6 := fun j ↦ by
      dsimp [r₆]
      rw [mul_pow, ← pow_mul, mul_comm (j.val % 3) 3, pow_mul, hω_cube, one_pow, mul_one]
      split_ifs <;> ring
    have hr₆_inj : Function.Injective r₆ := fun i j hij ↦ by
      have h3 : (r₆ i) ^ 3 = (r₆ j) ^ 3 := congrArg (· ^ 3) hij
      rw [hr₆_pow3, hr₆_pow3] at h3
      have hblk : i.val < 3 ↔ j.val < 3 := by
        by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
        · exact ⟨fun _ ↦ hj, fun _ ↦ hi⟩
        · simp only [hi, hj, ↓reduceIte] at h3; exact absurd h3 hα₀_ne_α₆
        · simp only [hi, hj, ↓reduceIte] at h3; exact absurd h3.symm hα₀_ne_α₆
        · exact ⟨fun h ↦ absurd h hi, fun h ↦ absurd h hj⟩
      have hpow : ω ^ (i.val % 3) = ω ^ (j.val % 3) := by
        apply mul_left_cancel₀ (show (if i.val < 3 then α₀ ^ 2 else α₆ ^ 2) ≠ 0 by
          split_ifs <;> [exact pow_ne_zero 2 hα₀_ne; exact pow_ne_zero 2 hα₆_ne])
        convert hij using 2; by_cases hi : i.val < 3 <;>
          [simp [hi, hblk.mp hi]; simp [hi, mt hblk.mpr hi]]
      have hmod : i.val % 3 = j.val % 3 := by
        have hi3 : i.val % 3 < 3 := Nat.mod_lt _ (by decide)
        have hj3 : j.val % 3 < 3 := Nat.mod_lt _ (by decide)
        have hinj_z := congrArg ZMod.val (hζ_inj
          (show ζ ^ (((2 * (i.val % 3) : ℕ) : ZMod 6)).val =
              ζ ^ (((2 * (j.val % 3) : ℕ) : ZMod 6)).val by
            rw [zmod6_pow_natCast hζ, zmod6_pow_natCast hζ, pow_mul, pow_mul]; exact hpow))
        rw [ZMod.val_natCast, ZMod.val_natCast] at hinj_z; omega
      ext; omega
    have hg₆_prod : g₆.map (algebraMap ℚ E) = ∏ j : Fin 6, (X - C (r₆ j)) := by
      dsimp [g₆]; rw [sexticTrinomial_def]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C]
      have hCω : (C ω : E[X]) ^ 2 + C ω + 1 = 0 := by
        rw [← C_pow, ← C_1, ← C_add, ← C_add, hω_cyc, C_0]
      have hfac0 := prod_three_eq_pow_three_sub hCω X (C (α₀ ^ 2))
      have hfac1 := prod_three_eq_pow_three_sub hCω X (C (α₆ ^ 2))
      rw [← C_pow (a := α₀ ^ 2) (n := 3), show (α₀ ^ 2) ^ 3 = α₀ ^ 6 by ring] at hfac0
      rw [← C_pow (a := α₆ ^ 2) (n := 3), show (α₆ ^ 2) ^ 3 = α₆ ^ 6 by ring] at hfac1
      rw [prod_fin6]; dsimp only [r₆]
      simp only [Fin.isValue, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte, Nat.zero_mod, pow_zero,
        mul_one, Fin.val_one, show (1 : ℕ) < 3 by decide, show 1 % 3 = 1 from rfl, pow_one,
        Fin.val_two, show (2 : ℕ) < 3 by decide, show 2 % 3 = 2 from rfl,
        show (3 : Fin 6).val = 3 from rfl, lt_self_iff_false, Nat.mod_self,
        show (4 : Fin 6).val = 4 from rfl, show ¬ (4 < 3) by decide,
        show (5 : Fin 6).val = 5 from rfl, show ¬ (5 < 3) by decide, C_mul, C_pow (a := ω)]
      rw [show (X - C (α₀ ^ 2)) * (X - C (α₀ ^ 2) * C ω) * (X - C (α₀ ^ 2) * C ω ^ 2) *
          (X - C (α₆ ^ 2)) * (X - C (α₆ ^ 2) * C ω) * (X - C (α₆ ^ 2) * C ω ^ 2) =
          ((X - C (α₀ ^ 2)) * (X - C (α₀ ^ 2) * C ω) * (X - C (α₀ ^ 2) * C ω ^ 2)) *
          ((X - C (α₆ ^ 2)) * (X - C (α₆ ^ 2) * C ω) * (X - C (α₆ ^ 2) * C ω ^ 2)) by ring,
        hfac0, hfac1]
      have hs : C (α₀ ^ 6) + C (α₆ ^ 6) = -C (algebraMap ℚ E a) := by rw [← C_add, hsum_six, C_neg]
      have hc : C (α₀ ^ 6) * C (α₆ ^ 6) = C (algebraMap ℚ E b) := by rw [← C_mul, hprod_six]
      linear_combination X ^ 3 * hs - hc
    have hg₆_splits : (g₆.map (algebraMap ℚ E)).Splits := by
      rw [hg₆_prod]; exact Polynomial.Splits.prod fun j _ ↦ Polynomial.Splits.X_sub_C (r₆ j)
    have : Fact ((g₆.map (algebraMap ℚ E)).Splits) := ⟨hg₆_splits⟩
    have hr₆_aeval : ∀ j : Fin 6, aeval (r₆ j) g₆ = 0 := fun j ↦ by
      rw [aeval_def, eval₂_eq_eval_map, hg₆_prod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    obtain ⟨e₆, ψ₆, hrange₆, _, hact₆⟩ :=
      permAction_of_roots hg₆_sep hg₆_mon.ne_zero hg₆_deg r₆ hr₆_inj hr₆_aeval
    rw [Polynomial.hasPermGaloisGroup_iff_splittingExtension E]
    refine ⟨hg₆_sep, hg₆_deg, e₆, ?_⟩; rw [hrange₆]
    have hψ₆_eq : ∀ σ : E ≃ₐ[ℚ] E, ∀ k s u₀ u₁, ψ₁₂ σ = wreathPerm12 k s u₀ u₁ →
        ψ₆ σ = wreathPerm6 k s (c3 u₀) (c3 u₁) := by
      intro σ k s u₀ u₁ hσ12; obtain ⟨hσω, hγ₀_σ, hγ₁_σ⟩ := hσ_ω_sq σ k s u₀ u₁ hσ12
      refine Perm.ext fun j ↦ hr₆_inj (Eq.symm ?_)
      rw [hact₆ σ j]; dsimp only [r₆]; rw [wreathPerm6_val, map_mul, map_pow]
      set m' : ZMod 3 := (if k then (-1 : ZMod 3) else 1) * (j.val : ZMod 3) +
        if j.val / 3 = 0 then c3 u₀ else c3 u₁
      have hm'_lt : m'.val < 3 := m'.val_lt; have hj_lt : j.val < 6 := j.isLt
      change (if 3 * (if s then 1 - j.val / 3 else j.val / 3) + m'.val < 3
        then α₀ ^ 2 else α₆ ^ 2) *
        ω ^ ((3 * (if s then 1 - j.val / 3 else j.val / 3) + m'.val) % 3) = _
      have hmod_w : (3 * (if s then 1 - j.val / 3 else j.val / 3) + m'.val) % 3 = m'.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm'_lt]
      have hcond : (if 3 * (if s then 1 - j.val / 3 else j.val / 3) + m'.val < 3
          then α₀ ^ 2 else α₆ ^ 2) =
          if (if s then ¬ j.val < 3 else j.val < 3) then α₀ ^ 2 else α₆ ^ 2 :=
        if_ctx_congr (by cases s <;> simp <;> omega) (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hω_j : (σ ω) ^ (j.val % 3) =
          ω ^ ((if k then (-1 : ZMod 3) else 1) * (j.val : ZMod 3)).val := by
        rw [hσω, ← ZMod.val_natCast 3 j.val]; cases k; · simp
        · simp only [↓reduceIte, neg_mul, one_mul, zmod3_pow_neg12 hω_cube]; ring
      rw [hcond, hmod_w, hω_j]; dsimp only [m']; rw [zmod3_pow_add12 hω_cube]
      by_cases hj : j.val < 3
      · have hdiv0 : j.val / 3 = 0 := by omega
        cases s <;> simp [hj, hdiv0, hγ₀_σ] <;> ring
      · have hdiv1 : j.val / 3 ≠ 0 := by omega
        cases s <;> simp [hj, hdiv1, hγ₁_σ] <;> ring
    ext π; simp only [MonoidHom.mem_range, Subgroup.mem_map, Subgroup.mem_subgroupOf]
    refine ⟨fun ⟨σ, hπ⟩ ↦ ?_, fun ⟨⟨x, hx_w12⟩, ⟨σ, hσ_eq⟩, hπ⟩ ↦ ?_⟩
    · obtain ⟨k, s, u₀, u₁, heq, _, _, _⟩ := hσ_coord σ; subst hπ
      exact ⟨⟨wreathPerm12 k s u₀ u₁, hw12_mem k s u₀ u₁⟩, ⟨σ, heq⟩,
        by rw [proj6OfWreath12_mk, hψ₆_eq σ k s u₀ u₁ heq]⟩
    · obtain ⟨k, s, u₀, u₁, heq, _, _, _⟩ := hσ_coord σ; subst hσ_eq; subst hπ
      exact ⟨σ, by rw [(Subtype.ext heq : (⟨ψ₁₂ σ, hx_w12⟩ : wreathGroup12) =
        ⟨wreathPerm12 k s u₀ u₁, hw12_mem k s u₀ u₁⟩), proj6OfWreath12_mk, hψ₆_eq σ k s u₀ u₁ heq]⟩
  have : IsGalois ℚ E := IsGalois.of_separable_splitting_field hf_sep
  let β₂ : E := (α₀ * α₆) ^ 3; let δ : E := α₀ ^ 6 - α₆ ^ 6; let ι : E := 2 * ζ - 1
  have hβ₂_sq : β₂ ^ 2 = algebraMap ℚ E b := by dsimp [β₂]; linear_combination hprod_six
  have hβ₂_ne : β₂ ≠ 0 := pow_ne_zero 3 (mul_ne_zero hα₀_ne hα₆_ne)
  have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hα₀_ne_α₆
  have hι_sq : ι ^ 2 = algebraMap ℚ E (-3) := by
    dsimp [ι]; simp only [map_neg, map_ofNat]; linear_combination 4 * hζ
  have hι_ne : ι ≠ 0 := fun h0 ↦ (by norm_num : (-3 : ℚ) ≠ 0)
    ((algebraMap ℚ E).injective (by rw [h0] at hι_sq; simpa using hι_sq.symm))
  have hact_β₂ : ∀ (σ : E ≃ₐ[ℚ] E) k s u₀ u₁, ψ₁₂ σ = wreathPerm12 k s u₀ u₁ →
      σ β₂ = β₂ * (-1 : E) ^ (u₀ + u₁).val := fun σ k s u₀ u₁ heq ↦ by
    obtain ⟨k', s', u₀', u₁', heq', _, hu₀, hu₁⟩ := hσ_coord σ
    obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm12_eq_iff (heq'.symm.trans heq)
    dsimp [β₂]; rw [map_pow, map_mul, hu₀, hu₁, show (if s' then α₆ else α₀) * ζ ^ u₀'.val *
      ((if s' then α₀ else α₆) * ζ ^ u₁'.val) = α₀ * α₆ * ζ ^ (u₀' + u₁').val by
        rw [zmod6_pow_add hζ]; cases s' <;> simp <;> ring,
      mul_pow, ← pow_mul, mul_comm _ 3, pow_mul, hζ3]
  have hact_δ : ∀ (σ : E ≃ₐ[ℚ] E) k s u₀ u₁, ψ₁₂ σ = wreathPerm12 k s u₀ u₁ →
      σ δ = δ * (-1 : E) ^ s.toNat := fun σ k s u₀ u₁ heq ↦ by
    obtain ⟨k', s', u₀', u₁', heq', _, hu₀, hu₁⟩ := hσ_coord σ
    obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm12_eq_iff (heq'.symm.trans heq)
    dsimp [δ]; rw [map_sub, map_pow, map_pow, hu₀, hu₁, mul_pow, mul_pow,
      ← pow_mul, mul_comm u₀'.val 6, pow_mul, hζ6, one_pow, mul_one,
      ← pow_mul, mul_comm u₁'.val 6, pow_mul, hζ6, one_pow, mul_one]; cases s' <;> simp
  have hact_ι : ∀ (σ : E ≃ₐ[ℚ] E) k s u₀ u₁, ψ₁₂ σ = wreathPerm12 k s u₀ u₁ →
      σ ι = ι * (-1 : E) ^ k.toNat := fun σ k s u₀ u₁ heq ↦ by
    obtain ⟨k', s', u₀', u₁', heq', hσζ, _, _⟩ := hσ_coord σ
    obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm12_eq_iff (heq'.symm.trans heq)
    dsimp [ι]; rw [map_sub, map_mul, map_ofNat, map_one, hσζ]; cases k'; · simp
    · simp only [↓reduceIte, hζ5, Bool.toNat_true, pow_one]; ring
  have hgal_sign_iff : ∀ (z : E) (q : ℚ) (P : Bool → Bool → ZMod 6 → ZMod 6 → Prop)
      (e_exp : Bool → Bool → ZMod 6 → ZMod 6 → ℕ), z ^ 2 = algebraMap ℚ E q → z ≠ 0 →
      (∀ (σ : E ≃ₐ[ℚ] E) k s u₀ u₁, ψ₁₂ σ = wreathPerm12 k s u₀ u₁ →
        σ z = z * (-1 : E) ^ e_exp k s u₀ u₁) →
      (∀ k s u₀ u₁, (e_exp k s u₀ u₁) % 2 = 0 ↔ P k s u₀ u₁) →
      (IsSquare q ↔ ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → P k s u₀ u₁) := by
    intro z q P e_exp hz hzne hact hp_iff; rw [isSquare_iff_forall_gal_fix hz]
    refine ⟨fun hfix k s u₀ u₁ ⟨σ, heq⟩ ↦ ?_, fun hcoord σ ↦ ?_⟩
    · have h := hfix σ; rwa [hact σ k s u₀ u₁ heq, mul_neg_one_pow_eq_self_iff hzne, hp_iff] at h
    · obtain ⟨k, s, u₀, u₁, heq, _, _, _⟩ := hσ_coord σ
      rw [hact σ k s u₀ u₁ heq, mul_neg_one_pow_eq_self_iff hzne, hp_iff]
      exact hcoord k s u₀ u₁ ⟨σ, heq⟩
  have hsq_b := hgal_sign_iff β₂ b (fun _ _ u₀ u₁ ↦ (u₀ + u₁).val % 2 = 0)
    (fun _ _ u₀ u₁ ↦ (u₀ + u₁).val) hβ₂_sq hβ₂_ne hact_β₂ (fun _ _ _ _ ↦ Iff.rfl)
  have hsq_bd := hgal_sign_iff (β₂ * δ) (b * (a ^ 2 - 4 * b))
    (fun _ s u₀ u₁ ↦ (u₀ + u₁).val % 2 = s.toNat) (fun _ s u₀ u₁ ↦ (u₀ + u₁).val + s.toNat)
    (by rw [mul_pow, hβ₂_sq, hdiff_sq, map_mul]) (mul_ne_zero hβ₂_ne hδ_ne)
    (fun σ k s u₀ u₁ h ↦ by
      rw [map_mul, hact_β₂ σ k s u₀ u₁ h, hact_δ σ k s u₀ u₁ h, pow_add]; ring)
    (fun _ s _ _ ↦ by cases s <;> simp; omega)
  have hsq_m3b := hgal_sign_iff (ι * β₂) (-3 * b)
    (fun k _ u₀ u₁ ↦ (u₀ + u₁).val % 2 = k.toNat) (fun k _ u₀ u₁ ↦ k.toNat + (u₀ + u₁).val)
    (by rw [mul_pow, hι_sq, hβ₂_sq, map_mul]) (mul_ne_zero hι_ne hβ₂_ne)
    (fun σ k s u₀ u₁ h ↦ by
      rw [map_mul, hact_ι σ k s u₀ u₁ h, hact_β₂ σ k s u₀ u₁ h, pow_add]; ring)
    (fun k _ _ _ ↦ by cases k <;> simp; omega)
  have hsq_3bd := hgal_sign_iff (ι * β₂ * δ) (3 * b * (4 * b - a ^ 2))
    (fun k s u₀ u₁ ↦ (u₀ + u₁).val % 2 = (xor s k).toNat)
    (fun k s u₀ u₁ ↦ k.toNat + (u₀ + u₁).val + s.toNat)
    (by rw [mul_pow, mul_pow, hι_sq, hβ₂_sq, hdiff_sq, ← map_mul, ← map_mul]; congr 1; ring)
    (mul_ne_zero (mul_ne_zero hι_ne hβ₂_ne) hδ_ne)
    (fun σ k s u₀ u₁ h ↦ by
      rw [map_mul, map_mul, hact_ι σ k s u₀ u₁ h, hact_β₂ σ k s u₀ u₁ h, hact_δ σ k s u₀ u₁ h,
        pow_add, pow_add]; ring)
    (fun k s _ _ ↦ by cases s <;> cases k <;> simp <;> omega)
  have hsq_cav := hgal_sign_iff (ι * δ) (cavalloDiscr a b) (fun k s _ _ ↦ k = s)
    (fun k s _ _ ↦ k.toNat + s.toNat)
    (by rw [mul_pow, hι_sq, hdiff_sq, cavalloDiscr_def, ← map_mul]; congr 1; ring)
    (mul_ne_zero hι_ne hδ_ne)
    (fun σ k s u₀ u₁ h ↦ by rw [map_mul, hact_ι σ k s u₀ u₁ h, hact_δ σ k s u₀ u₁ h, pow_add]; ring)
    (fun k s _ _ ↦ by cases k <;> cases s <;> simp)
  have hsq_sb : ∀ sb : ℚ, sb ^ 2 = b →
      (IsSquare (3 * (a + 2 * sb)) ∨ IsSquare (3 * (a - 2 * sb)) ↔
        (∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → u₀.val % 2 = (xor s k).toNat) ∨
        (∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → u₀.val % 2 = k.toNat)) := by
    intro sb hsb
    have heven : ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → u₁.val % 2 = u₀.val % 2 :=
      fun k s u₀ u₁ hmem ↦ zmod6_u1_mod2_of_sum u₀ u₁
        (hsq_b.mp ⟨sb, by linear_combination -hsb⟩ k s u₀ u₁ hmem)
    have hcore : ∀ c : ℚ, c ^ 2 = b → β₂ = algebraMap ℚ E c →
        (IsSquare (3 * (a - 2 * c)) ↔
          ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → u₀.val % 2 = k.toNat) ∧
        (IsSquare (3 * (a + 2 * c)) ↔
          ∀ k s u₀ u₁, wreathPerm12 k s u₀ u₁ ∈ H → u₀.val % 2 = (xor s k).toNat) := by
      intro c hc hβc; let z_p : E := ι * (α₀ ^ 3 + α₆ ^ 3); let z_m : E := ι * (α₀ ^ 3 - α₆ ^ 3)
      have hprod3 : α₀ ^ 3 * α₆ ^ 3 = algebraMap ℚ E c :=
        (show α₀ ^ 3 * α₆ ^ 3 = β₂ by dsimp [β₂]; ring).trans hβc
      have hzp_sq : z_p ^ 2 = algebraMap ℚ E (3 * (a - 2 * c)) := by
        dsimp only [z_p]; rw [mul_pow, hι_sq]; simp only [map_mul, map_sub, map_ofNat, map_neg]
        linear_combination -3 * hsum_six - 6 * hprod3
      have hzm_sq : z_m ^ 2 = algebraMap ℚ E (3 * (a + 2 * c)) := by
        dsimp only [z_m]; rw [mul_pow, hι_sq]; simp only [map_mul, map_add, map_ofNat, map_neg]
        linear_combination -3 * hsum_six + 6 * hprod3
      have hmul : (a - 2 * c) * (a + 2 * c) = a ^ 2 - 4 * b := by linear_combination -4 * hc
      have hzp_ne : z_p ≠ 0 := fun h0 ↦ hd_ne (by
        have hq : 3 * (a - 2 * c) = 0 :=
          (algebraMap ℚ E).injective (by rw [map_zero, ← hzp_sq, h0, sq, zero_mul])
        rw [← hmul, show a - 2 * c = 0 by linarith, zero_mul])
      have hzm_ne : z_m ≠ 0 := fun h0 ↦ hd_ne (by
        have hq : 3 * (a + 2 * c) = 0 :=
          (algebraMap ℚ E).injective (by rw [map_zero, ← hzm_sq, h0, sq, zero_mul])
        rw [← hmul, show a + 2 * c = 0 by linarith, mul_zero])
      have hact_pm : ∀ (σ : E ≃ₐ[ℚ] E) k s u₀ u₁, ψ₁₂ σ = wreathPerm12 k s u₀ u₁ →
          σ z_p = z_p * (-1 : E) ^ (k.toNat + u₀.val) ∧
          σ z_m = z_m * (-1 : E) ^ (k.toNat + s.toNat + u₀.val) := by
        intro σ k s u₀ u₁ heq; obtain ⟨k', s', u₀', u₁', heq', _, hu₀, hu₁⟩ := hσ_coord σ
        obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm12_eq_iff (heq'.symm.trans heq)
        have hpow_eq : (-1 : E) ^ u₁'.val = (-1 : E) ^ u₀'.val :=
          neg_one_pow_eq_of_mod_eq (heven k' s' u₀' u₁' ⟨σ, heq⟩)
        have h3_0 : σ (α₀ ^ 3) = (if s' then α₆ ^ 3 else α₀ ^ 3) * (-1 : E) ^ u₀'.val := by
          rw [map_pow, hu₀, mul_pow, ← pow_mul, mul_comm _ 3, pow_mul, hζ3]; cases s' <;> simp
        have h3_1 : σ (α₆ ^ 3) = (if s' then α₀ ^ 3 else α₆ ^ 3) * (-1 : E) ^ u₀'.val := by
          rw [map_pow, hu₁, mul_pow, ← pow_mul, mul_comm _ 3, pow_mul, hζ3, hpow_eq]
          cases s' <;> simp
        dsimp only [z_p, z_m]
        rw [map_mul, map_mul, hact_ι σ k' s' u₀' u₁' heq, map_add, map_sub, h3_0, h3_1]
        exact ⟨by rw [pow_add]; cases s' <;> simp <;> ring,
               by rw [pow_add, pow_add]; cases s' <;> simp <;> ring⟩
      exact ⟨hgal_sign_iff z_p (3 * (a - 2 * c)) (fun k _ u₀ _ ↦ u₀.val % 2 = k.toNat)
          (fun k _ u₀ _ ↦ k.toNat + u₀.val) hzp_sq hzp_ne
          (fun σ k s u₀ u₁ h ↦ (hact_pm σ k s u₀ u₁ h).1)
          (fun k _ _ _ ↦ by cases k <;> simp; omega),
        hgal_sign_iff z_m (3 * (a + 2 * c)) (fun k s u₀ _ ↦ u₀.val % 2 = (xor s k).toNat)
          (fun k s u₀ _ ↦ k.toNat + s.toNat + u₀.val) hzm_sq hzm_ne
          (fun σ k s u₀ u₁ h ↦ (hact_pm σ k s u₀ u₁ h).2)
          (fun k s _ _ ↦ by cases s <;> cases k <;> simp <;> omega)⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (show β₂ ^ 2 = (algebraMap ℚ E sb) ^ 2 by rw [hβ₂_sq, ← map_pow, hsb]) with hpos | hneg
    · obtain ⟨h1, h2⟩ := hcore sb hsb hpos; rw [h2, h1]
    · obtain ⟨h1, h2⟩ := hcore (-sb) (by linear_combination hsb) (by rw [map_neg, hneg])
      rw [show 3 * (a - 2 * (-sb)) = 3 * (a + 2 * sb) by ring] at h1
      rw [show 3 * (a + 2 * (-sb)) = 3 * (a - 2 * sb) by ring] at h2; rw [h1, h2, or_comm]
  have hcube_b : IsCube b → ∃ r : ZMod 6, r.val % 2 = 0 ∧ ∀ k s u₀ u₁,
      wreathPerm12 k s u₀ u₁ ∈ H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom →
        (u₀ + u₁).val % 3 = 0 := by
    rw [isCube_iff]; rintro ⟨c, hc⟩; let p3 : ZMod 3 → E := fun m ↦ (α₀ * α₆) ^ 2 * ω ^ m.val
    have hp3_zero : (algebraMap ℚ E c - p3 0) * (algebraMap ℚ E c - p3 1) *
        (algebraMap ℚ E c - p3 2) = 0 := by
      dsimp only [p3]; rw [ZMod.val_zero, pow_zero, mul_one, ZMod.val_one, pow_one,
        show (2 : ZMod 3).val = 2 by decide, prod_three_eq_pow_three_sub hω_cyc,
        show ((α₀ * α₆) ^ 2) ^ 3 = algebraMap ℚ E b by linear_combination hprod_six,
        ← map_pow, ← hc, sub_self]
    obtain ⟨m, hm_bot⟩ : ∃ m : ZMod 3, p3 m ∈ (⊥ : IntermediateField ℚ E) := by
      rcases mul_eq_zero.mp hp3_zero with h01 | h2
      · exact (mul_eq_zero.mp h01).elim (fun h0 ↦ ⟨0, ⟨c, sub_eq_zero.mp h0⟩⟩)
          (fun h1 ↦ ⟨1, ⟨c, sub_eq_zero.mp h1⟩⟩)
      · exact ⟨2, ⟨c, sub_eq_zero.mp h2⟩⟩
    rw [← IsGalois.fixedField_top, IntermediateField.mem_fixedField_iff] at hm_bot
    let r : ZMod 6 := (2 * m.val : ℕ)
    refine ⟨r, by fin_cases m <;> dsimp [r] <;> decide, fun k s u₀ u₁ hmem ↦ ?_⟩
    rw [Subgroup.mem_map] at hmem; obtain ⟨g, hgH, hg_conj⟩ := hmem
    obtain ⟨k', s', v₀, v₁, rfl⟩ := hH_le hgH
    rw [MulEquiv.coe_toMonoidHom, conj_wreathPerm12_shift_left] at hg_conj
    obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm12_eq_iff hg_conj
    obtain ⟨σ, _, hσζ, hu₀, hu₁⟩ := (hH_coord_mem k' s' v₀ v₁).mp hgH
    have hfix := hm_bot σ (Subgroup.mem_top σ); dsimp [p3, ω] at hfix
    rw [map_mul, map_pow, map_mul, hu₀, hu₁, map_pow, map_pow, hσζ,
      show ((if s' then α₆ else α₀) * ζ ^ v₀.val * ((if s' then α₀ else α₆) * ζ ^ v₁.val)) ^ 2 =
        (α₀ * α₆) ^ 2 * ζ ^ (((2 * (v₀ + v₁).val : ℕ) : ZMod 6)).val by
          rw [show (if s' then α₆ else α₀) * ζ ^ v₀.val * ((if s' then α₀ else α₆) * ζ ^ v₁.val) =
            α₀ * α₆ * ζ ^ (v₀ + v₁).val by rw [zmod6_pow_add hζ]; cases s' <;> simp <;> ring,
            mul_pow, zmod6_pow_natCast hζ, mul_comm 2, pow_mul],
      show (((if k' then ζ ^ 5 else ζ) ^ 2) ^ m.val) = ζ ^ (if k' then -r else r).val by
        dsimp [r]; cases k' <;>
          [simp only [Bool.false_eq_true, ↓reduceIte, zmod6_pow_natCast hζ, pow_mul];
           (simp only [↓reduceIte, zmod6_pow_neg hζ, zmod6_pow_natCast hζ]; ring)],
      mul_assoc, ← zmod6_pow_add hζ,
      show (ζ ^ 2) ^ m.val = ζ ^ r.val by dsimp [r]; rw [zmod6_pow_natCast hζ, pow_mul]] at hfix
    exact zmod6_cube_conj_mod3 k' s'
      (hζ_inj (mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hα₀_ne hα₆_ne)) hfix))
  have hred_cub : ¬ Irreducible (cavalloCubic a b) → ∃ r : ZMod 6, r.val % 2 = 0 ∧ ∀ k s u₀ u₁,
      wreathPerm12 k s u₀ u₁ ∈ H.map (MulAut.conj (wreathPerm12 false false r 0)).toMonoidHom →
        (u₀ - u₁).val % 3 = 0 := by
    intro hnot_irr; obtain ⟨ρ, hρ_eval⟩ := exists_rat_root_of_not_irreducible_cubic
      (monic_cavalloCubic a b) (natDegree_cavalloCubic a b) hnot_irr
    let γ₀ : E := α₀ ^ 2; let γ₁ : E := α₆ ^ 2
    have hfac := cavalloCubic_eq_prod
      (show γ₀ ^ 3 + γ₁ ^ 3 = -algebraMap ℚ E a by dsimp [γ₀, γ₁]; linear_combination hsum_six)
      (show γ₀ ^ 3 * γ₁ ^ 3 = algebraMap ℚ E b by dsimp [γ₀, γ₁]; linear_combination hprod_six)
      hω_cube hω_ne
    let m_cub : ZMod 3 → E := fun j ↦ γ₀ ^ 2 * γ₁ * ω ^ j.val + γ₀ * γ₁ ^ 2 * ω ^ (2 * j).val
    have hm_inj : Function.Injective m_cub :=
      cavallo_roots_injective (pow_ne_zero 2 hα₀_ne) (pow_ne_zero 2 hα₆_ne)
        (by dsimp [γ₀, γ₁]; rwa [← pow_mul, ← pow_mul]) hω_cyc
    have heval_E : ((cavalloCubic a b).map (algebraMap ℚ E)).eval (algebraMap ℚ E ρ) = 0 := by
      rw [eval_map, eval₂_hom, hρ_eval, map_zero]
    rw [hfac, eval_mul, eval_mul, eval_sub, eval_sub, eval_sub, eval_X, eval_C, eval_C, eval_C]
      at heval_E
    obtain ⟨j, hj_bot⟩ : ∃ j : ZMod 3, m_cub j ∈ (⊥ : IntermediateField ℚ E) := by
      rcases mul_eq_zero.mp heval_E with h01 | h2
      · rcases mul_eq_zero.mp h01 with h0 | h1
        · exact ⟨0, ⟨ρ, by dsimp only [m_cub]; rw [ZMod.val_zero, mul_zero, ZMod.val_zero,
            pow_zero, mul_one, mul_one]; exact sub_eq_zero.mp h0⟩⟩
        · exact ⟨1, ⟨ρ, by dsimp only [m_cub]; rw [ZMod.val_one, pow_one,
            show (2 * (1 : ZMod 3)).val = 2 by decide]; exact sub_eq_zero.mp h1⟩⟩
      · exact ⟨2, ⟨ρ, by dsimp only [m_cub]; rw [show (2 : ZMod 3).val = 2 by decide,
          show (2 * (2 : ZMod 3)).val = 1 by decide, pow_one]; exact sub_eq_zero.mp h2⟩⟩
    rw [← IsGalois.fixedField_top, IntermediateField.mem_fixedField_iff] at hj_bot
    let r : ZMod 6 := -((2 * j.val : ℕ) : ZMod 6)
    refine ⟨r, by fin_cases j <;> dsimp [r] <;> decide, fun k s u₀ u₁ hmem ↦ ?_⟩
    rw [Subgroup.mem_map] at hmem; obtain ⟨g, hgH, hg_conj⟩ := hmem
    obtain ⟨k', s', v₀, v₁, rfl⟩ := hH_le hgH
    rw [MulEquiv.coe_toMonoidHom, conj_wreathPerm12_shift_left] at hg_conj
    obtain ⟨rfl, rfl, rfl, rfl⟩ := wreathPerm12_eq_iff hg_conj
    obtain ⟨σ, heq, _, _, _⟩ := (hH_coord_mem k' s' v₀ v₁).mp hgH
    obtain ⟨hσω, hγ₀_σ, hγ₁_σ⟩ := hσ_ω_sq σ k' s' v₀ v₁ heq
    have hm_act : σ (m_cub j) =
        m_cub (if s' then c3 v₀ + 2 * c3 v₁ + 2 * (if k' then -j else j)
               else 2 * c3 v₀ + c3 v₁ + (if k' then -j else j)) := by
      dsimp only [m_cub]; rw [map_add, map_mul, map_mul, map_mul, map_mul, map_pow σ γ₀ 2,
        map_pow σ γ₁ 2, map_pow σ ω j.val, map_pow σ ω (2 * j).val]
      dsimp only [γ₀, γ₁]; rw [hγ₀_σ, hγ₁_σ, hσω,
        show (if k' then ω ^ 2 else ω) ^ j.val = ω ^ (if k' then -j else j).val by
          cases k' <;> [simp; (simp only [↓reduceIte, zmod3_pow_neg12 hω_cube]; ring)],
        show (if k' then ω ^ 2 else ω) ^ (2 * j).val = ω ^ (2 * (if k' then -j else j)).val by
          cases k' <;> [simp; (simp only [↓reduceIte]; rw [← pow_mul, mul_comm 2 (2 * j).val,
            pow_mul, zmod3_pow_two_mul12 hω_cube, zmod3_pow_two_mul12 hω_cube,
            zmod3_pow_neg12 hω_cube])]]
      have hlin1 : ∀ x y z : ZMod 3, ω ^ (x + y + z).val = ω ^ x.val * ω ^ y.val * ω ^ z.val :=
        fun x y z ↦ by rw [zmod3_pow_add12 hω_cube, zmod3_pow_add12 hω_cube]
      have hlin2 : ∀ x y z : ZMod 3,
          ω ^ (2 * (x + y + z)).val = (ω ^ x.val) ^ 2 * (ω ^ y.val) ^ 2 * (ω ^ z.val) ^ 2 :=
        fun x y z ↦ by rw [zmod3_pow_two_mul12 hω_cube, hlin1]; ring
      have h4 : ∀ x : ZMod 3, ((ω ^ x.val) ^ 2) ^ 2 = ω ^ x.val := fun x ↦ by
        rw [show ((ω ^ x.val) ^ 2) ^ 2 = (ω ^ 3) ^ x.val * ω ^ x.val by ring, hω_cube, one_pow,
          one_mul]
      cases s' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rw [hlin1, hlin2] <;> simp only [zmod3_pow_two_mul12 hω_cube, h4] <;> ring
    exact zmod6_cavallo_conj_mod3 j k' s' v₀ v₁ (hm_inj (hm_act.symm.trans (hj_bot σ (by trivial))))
  have hroots_gen : ∀ x : E, x ∈ Algebra.adjoin ℚ (Set.range r₁₂) := fun x ↦ by
    have hsub : (f.rootSet E : Set E) ⊆ Set.range r₁₂ := fun y hy ↦ ⟨e₁₂ ⟨y, hy⟩,
      (he₁₂_symm (e₁₂ ⟨y, hy⟩)).symm.trans (congrArg Subtype.val (e₁₂.symm_apply_apply ⟨y, hy⟩))⟩
    exact Algebra.adjoin_mono hsub (by rw [SplittingField.adjoin_rootSet]; exact Algebra.mem_top)
  obtain ⟨m2, m3, ⟨hm2_cases, hm2_1, hm2_2, hm2_4⟩, hm3_cases, hm3_one, hfin_E⟩ :=
    splittingField_finrank_dodecic hirr E hα₀_aeval hα₀_eq hα₀_ne hα₆_ne hprod_six hζ hroots_gen
  have hcard_H : Nat.card H = 12 * m2 * m3 :=
    (hperm_gal.natCard_gal.symm.trans (Polynomial.Gal.card_of_separable hf_sep)).trans hfin_E
  exact ⟨H, hperm_gal, hH_le, hH_trans, hperm_g₆, hsq_b, hsq_bd, hsq_m3b, hsq_3bd, hsq_cav,
    hsq_sb, hcube_b, hred_cub, ⟨m2, m3, hm2_cases, hm2_1, hm2_2, hm2_4, hm3_cases, hm3_one,
      fun h9 ↦ by rw [hcard_H] at h9; rcases hm2_cases with rfl | rfl | rfl <;>
        rcases hm3_cases with rfl | rfl <;> omega, hcard_H⟩⟩
end Papers.arxiv_2410_00870
end
