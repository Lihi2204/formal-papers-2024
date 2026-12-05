module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11915.Defs

import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hitting Set Generators: Extension Invariance and Optimal Density (`arXiv:2402.11915` §2)

This module proves the hitting set generator results used in `arXiv:2402.11915`:

* `fact_extension` (`fact:extension`, `main.tex:218-224`): an HSG of density $1 - \delta$ over a
  field $\mathbb{F}$ remains an HSG of density $1 - \delta$ over any extension field $\mathbb{K}$.
* `thm_optimalHSG` (`thm:optimalHSG`, `main.tex:210-214`): unconditional existence under standard
  Lean axioms of an HSG for $n$-variate degree-$\le d$ polynomials over $\mathbb{F}_q$ with
  density $1 - \delta$ and seed length $O(d \log n + \log(1/\delta))$ whenever $q \ge C d / \delta$.
-/

public section

namespace Papers.arxiv_2402_11915

/-! ### 1. Extension-Field Invariance (`fact:extension`) -/

/-- An HSG $H : S \to \mathbb{F}^n$ with density $1 - \delta$ for $n$-variate polynomials of degree
at most $d$ over a field $\mathbb{F}$ is also an HSG with density $1 - \delta$ over any extension
field $\mathbb{K}$ of $\mathbb{F}$ (`fact:extension`, `main.tex:218-224`). -/
theorem fact_extension {F K : Type*} [Field F] [Field K] [Algebra F K]
    {S : Type*} [Fintype S] {n d : ℕ} {δ : ℝ} {H : S → (Fin n → F)}
    (hH : IsPolyHSG n d δ H) :
    IsPolyHSG n d δ (fun y i ↦ algebraMap F K (H y i)) := by
  classical
  intro f hf hdeg
  let b := Module.Basis.ofVectorSpace F K
  have hne_coeff : ∃ m : Fin n →₀ ℕ, f.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (MvPolynomial.ext _ _ fun m ↦ by simpa using h m)
  obtain ⟨m₀, hm₀⟩ := hne_coeff
  have hne_coord : ∃ ι, b.repr (f.coeff m₀) ι ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : b.repr (f.coeff m₀) = 0 := Finsupp.ext h
    exact hm₀ (b.repr.map_eq_zero_iff.mp h0)
  obtain ⟨ι, hι⟩ := hne_coord
  let l : K →ₗ[F] F := (Finsupp.lapply ι).comp b.repr.toLinearMap
  let fι : MvPolynomial (Fin n) F :=
    ∑ m ∈ f.support, MvPolynomial.monomial m (l (f.coeff m))
  have hfι_coeff : ∀ m, fι.coeff m = l (f.coeff m) := by
    intro m
    simp only [fι, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm]
      · intro h; exact absurd hm h
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k ≠ m := fun h ↦ hm (h ▸ hk)
      simp [hkm]
  have hfι_ne : fι ≠ 0 := by
    intro h0
    have := congr_arg (fun p : MvPolynomial (Fin n) F ↦ p.coeff m₀) h0
    rw [hfι_coeff, AddMonoidAlgebra.coeff_zero] at this
    exact hι this
  have hfι_deg : fι.totalDegree ≤ d := by
    refine le_trans ?_ hdeg
    rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
    refine Finset.sup_mono fun m hm ↦ ?_
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [hfι_coeff] at hm
    intro hc0
    exact hm (by rw [hc0, map_zero])
  have heval_eq : ∀ y : S,
      l (MvPolynomial.eval (fun i ↦ algebraMap F K (H y i)) f) = MvPolynomial.eval (H y) fι := by
    intro y
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', map_sum]
    have hsub : fι.support ⊆ f.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [hfι_coeff] at hm
      intro hc0; exact hm (by rw [hc0, map_zero])
    have hterm : ∀ m : Fin n →₀ ℕ,
        l (f.coeff m * ∏ i : Fin n, algebraMap F K (H y i) ^ m i) =
          l (f.coeff m) * ∏ i : Fin n, H y i ^ m i := by
      intro m
      have hprod : (∏ i : Fin n, algebraMap F K (H y i) ^ m i) =
          algebraMap F K (∏ i : Fin n, H y i ^ m i) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_pow]
      rw [hprod, mul_comm (f.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hfι_coeff, hterm]
    · intro m _ hm
      rw [hterm, ← hfι_coeff, MvPolynomial.notMem_support_iff.mp hm, zero_mul]
  have hsubset :
      {y : S | MvPolynomial.eval (fun i ↦ algebraMap F K (H y i)) f = 0} ⊆
        {y : S | MvPolynomial.eval (H y) fι = 0} := by
    intro y hy
    change MvPolynomial.eval (H y) fι = 0
    rw [← heval_eq y, hy, map_zero]
  have hncard :
      Set.ncard {y : S | MvPolynomial.eval (fun i ↦ algebraMap F K (H y i)) f = 0} ≤
        Set.ncard {y : S | MvPolynomial.eval (H y) fι = 0} :=
    Set.ncard_le_ncard hsubset (Set.toFinite _)
  refine le_trans ?_ (hH fι hfι_ne hfι_deg)
  gcongr

/-! ### 2. Optimal-Density HSG Existence (`thm:optimalHSG`) -/

private noncomputable def boundedMonomials (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.univ : Finset (Fin d → Option (Fin n))).image
    (fun t ↦ ∑ j : Fin d, match t j with | none => 0 | some i => Finsupp.single i 1)

private lemma mem_boundedMonomials_of_sum_le {n d : ℕ} {m : Fin n →₀ ℕ}
    (hm : m.sum (fun _ e ↦ e) ≤ d) : m ∈ boundedMonomials n d := by
  classical
  have hex : ∀ (k : ℕ) (s : Fin n →₀ ℕ), s.sum (fun _ e ↦ e) ≤ k →
      ∃ t : Fin k → Option (Fin n),
        (∑ j : Fin k, match t j with | none => 0 | some i => Finsupp.single i 1) = s := by
    intro k
    induction k with
    | zero =>
      intro s hs
      refine ⟨Fin.elim0, ?_⟩
      ext i
      have hi : s i = 0 := by
        by_contra hne
        have hmem : i ∈ s.support := Finsupp.mem_support_iff.mpr hne
        have hle := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hmem
        have : s.sum (fun _ e ↦ e) = ∑ j ∈ s.support, s j := rfl
        omega
      simp [hi]
    | succ k ih =>
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0
        exact ⟨fun _ ↦ none, by simp⟩
      · obtain ⟨i₀, hi₀⟩ : ∃ i, s i ≠ 0 := by
          by_contra h; push Not at h; exact hs0 (Finsupp.ext h)
        let s' : Fin n →₀ ℕ := s - Finsupp.single i₀ 1
        have hs'_add : s' + Finsupp.single i₀ 1 = s := by
          ext j
          simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hj : i₀ = j
          · subst hj; simp only [ite_true]; omega
          · simp [hj]
        have hs'_sum : s'.sum (fun _ e ↦ e) + 1 = s.sum (fun _ e ↦ e) := by
          rw [← hs'_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl]
        obtain ⟨t', ht'⟩ := ih s' (by omega)
        refine ⟨Fin.cons (some i₀) t', ?_⟩
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, ht']
        rw [add_comm]
        exact hs'_add
  obtain ⟨t, ht⟩ := hex d m hm
  exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩

private lemma card_boundedMonomials_le (n d : ℕ) :
    (boundedMonomials n d).card ≤ (n + 1) ^ d := by
  calc (boundedMonomials n d).card
      ≤ (Finset.univ : Finset (Fin d → Option (Fin n))).card := Finset.card_image_le
    _ = (n + 1) ^ d := by simp [Fintype.card_pi]

private lemma card_boundedMonomials_pos (n d : ℕ) : 0 < (boundedMonomials n d).card :=
  Finset.card_pos.mpr ⟨0, mem_boundedMonomials_of_sum_le (by simp)⟩

private noncomputable def polyCoeffEquiv (F : Type*) [CommSemiring F] (n d : ℕ) :
    {f : MvPolynomial (Fin n) F // f.totalDegree ≤ d} ↪ (boundedMonomials n d → F) where
  toFun f m := f.1.coeff m.1
  inj' := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    apply Subtype.ext
    ext m
    by_cases hm : m.sum (fun _ e ↦ e) ≤ d
    · exact congr_fun h ⟨m, mem_boundedMonomials_of_sum_le hm⟩
    · have hf0 : f.coeff m = 0 := by
        by_contra hne
        have hmem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : m.sum (fun _ e ↦ e) ≤ f.totalDegree :=
          Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
        omega
      have hg0 : g.coeff m = 0 := by
        by_contra hne
        have hmem : m ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : m.sum (fun _ e ↦ e) ≤ g.totalDegree :=
          Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
        omega
      rw [hf0, hg0]

private lemma card_lowDegPolys_le (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    Nat.card {f : MvPolynomial (Fin n) F // f.totalDegree ≤ d} ≤
      (Fintype.card F) ^ (boundedMonomials n d).card := by
  have : Finite {f : MvPolynomial (Fin n) F // f.totalDegree ≤ d} :=
    Finite.of_injective _ (polyCoeffEquiv F n d).injective
  calc Nat.card {f : MvPolynomial (Fin n) F // f.totalDegree ≤ d}
      ≤ Nat.card (boundedMonomials n d → F) :=
        Nat.card_le_card_of_injective _ (polyCoeffEquiv F n d).injective
    _ = (Fintype.card F) ^ (boundedMonomials n d).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]

private lemma sum_pow_count_eq {α : Type*} [Fintype α] [DecidableEq α]
    (M : ℕ) (Z : Finset α) (c : ℝ) :
    ∑ H : Fin M → α, c ^ (Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z)).card =
      ((Z.card : ℝ) * c + ((Fintype.card α - Z.card : ℕ) : ℝ)) ^ M := by
  have hterm : ∀ H : Fin M → α,
      c ^ (Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z)).card =
        ∏ y : Fin M, if H y ∈ Z then c else 1 := by
    intro H
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin M) (x : α) ↦ if x ∈ Z then c else 1)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have h1 : (Finset.univ.filter (fun x : α ↦ x ∈ Z)).card = Z.card := by
    congr 1; ext x; simp
  have h2 : (Finset.univ.filter (fun x : α ↦ x ∉ Z)).card = Fintype.card α - Z.card := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (p := fun x ↦ x ∈ Z)
    rw [Finset.card_univ, h1] at hadd
    omega
  rw [h1, h2]

private lemma prob_bad_hsg_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d M : ℕ} {δ : ℝ} (hδ : 0 < δ) (hd : 1 ≤ d)
    (hq : 16 * (d : ℝ) / δ ≤ (Fintype.card F : ℝ))
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) (hdeg : f.totalDegree ≤ d) :
    ((Finset.univ.filter (fun H : Fin M → (Fin n → F) ↦
        δ < ((Finset.univ.filter (fun y : Fin M ↦ MvPolynomial.eval (H y) f = 0)).card : ℝ) /
          (M : ℝ))).card : ℝ) ≤
      ((Fintype.card F : ℝ) ^ n) ^ M *
        Real.exp (- (M : ℝ) * δ *
          (Real.log (δ * (Fintype.card F : ℝ) / (4 * (d : ℝ))) - 1 / 4)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set Z : Finset (Fin n → F) := Finset.univ.filter (fun x ↦ MvPolynomial.eval x f = 0)
  have hSZ : (Z.card : ℝ) / (q ^ n) ≤ (d : ℝ) / q := by
    have hsz := MvPolynomial.schwartz_zippel_totalDegree (R := F) hf (Finset.univ : Finset F)
    have hpi : Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset F)) = Finset.univ := by
      ext x; simp
    rw [hpi, Finset.card_univ] at hsz
    have hszR : ((Z.card : ℕ) : ℝ) / (q ^ n) ≤ (f.totalDegree : ℝ) / q := by
      have h1 : (((Z.card : ℚ≥0) / ((Fintype.card F : ℚ≥0) ^ n) : ℚ≥0) : ℝ) ≤
          (((f.totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0) : ℚ≥0) : ℝ) := by
        exact_mod_cast hsz
      simpa [q] using h1
    exact hszR.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdeg) hq_pos.le)
  set c : ℝ := δ * q / (4 * (d : ℝ))
  have hc_ge : 4 ≤ c := by
    dsimp [c]
    rw [le_div_iff₀ (by positivity)]
    have hq' : 16 * (d : ℝ) ≤ q * δ := (div_le_iff₀ hδ).mp hq
    linarith
  have hc_pos : 0 < c := by linarith
  have hc_ge_one : 1 ≤ c := by linarith
  have hZ_le : (Z.card : ℝ) ≤ q ^ n * ((d : ℝ) / q) := by
    have hqn_pos : 0 < q ^ n := pow_pos hq_pos n
    simpa [mul_comm] using (div_le_iff₀ hqn_pos).mp hSZ
  have hZ_le_card : Z.card ≤ Fintype.card (Fin n → F) := by
    simpa using Finset.card_le_univ Z
  have hstep :
      (Z.card : ℝ) * c + ((Fintype.card (Fin n → F) - Z.card : ℕ) : ℝ) ≤
        q ^ n * Real.exp (δ / 4) := by
    have hcard_fn : (Fintype.card (Fin n → F) : ℝ) = q ^ n := by
      simp [q, Fintype.card_pi]
    rw [Nat.cast_sub hZ_le_card, hcard_fn]
    have hlin : (Z.card : ℝ) * c + (q ^ n - (Z.card : ℝ)) =
        q ^ n + (Z.card : ℝ) * (c - 1) := by ring
    rw [hlin]
    have h1 : (Z.card : ℝ) * (c - 1) ≤ q ^ n * ((d : ℝ) / q) * c := by
      have hcm : (Z.card : ℝ) * (c - 1) ≤ (Z.card : ℝ) * c := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hZ_le hc_pos.le
      linarith
    have hcp : (d : ℝ) / q * c = δ / 4 := by
      dsimp [c]
      field_simp [hq_pos.ne', hd_pos.ne']
    have h2 : q ^ n + (Z.card : ℝ) * (c - 1) ≤ q ^ n * (1 + δ / 4) := by
      calc q ^ n + (Z.card : ℝ) * (c - 1)
          ≤ q ^ n + q ^ n * ((d : ℝ) / q) * c := by linarith
        _ = q ^ n * (1 + (d : ℝ) / q * c) := by ring
        _ = q ^ n * (1 + δ / 4) := by rw [hcp]
    have hexp : 1 + δ / 4 ≤ Real.exp (δ / 4) := by
      linarith [Real.add_one_le_exp (δ / 4)]
    exact h2.trans (mul_le_mul_of_nonneg_left hexp (pow_nonneg hq_pos.le n))
  set Bad := Finset.univ.filter (fun H : Fin M → (Fin n → F) ↦
    δ < ((Finset.univ.filter (fun y : Fin M ↦ MvPolynomial.eval (H y) f = 0)).card : ℝ) /
      (M : ℝ))
  by_cases hM : M = 0
  · subst hM
    have hBad0 : Bad = ∅ := by
      ext H; simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt, Nat.cast_zero, div_zero]
      exact hδ.le
    rw [hBad0, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hmarkov :
        (Bad.card : ℝ) * c ^ ((M : ℝ) * δ) ≤
          ∑ H : Fin M → (Fin n → F),
            c ^ (Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z)).card := by
      calc (Bad.card : ℝ) * c ^ ((M : ℝ) * δ)
          = ∑ _H ∈ Bad, c ^ ((M : ℝ) * δ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ H ∈ Bad,
              c ^ (Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z)).card := by
            refine Finset.sum_le_sum fun H hH ↦ ?_
            have hlt : δ < ((Finset.univ.filter
                (fun y : Fin M ↦ MvPolynomial.eval (H y) f = 0)).card : ℝ) / (M : ℝ) :=
              (Finset.mem_filter.mp hH).2
            have hcnt_gt : (M : ℝ) * δ <
                ((Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z)).card : ℝ) := by
              have heq : Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z) =
                  Finset.univ.filter (fun y : Fin M ↦ MvPolynomial.eval (H y) f = 0) := by
                ext y; simp [Z]
              rw [heq]
              have := (lt_div_iff₀ hM_pos).mp hlt
              linarith
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hc_ge_one hcnt_gt.le
        _ ≤ ∑ H : Fin M → (Fin n → F),
              c ^ (Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z)).card := by
            refine Finset.sum_le_univ_sum_of_nonneg fun H ↦ pow_nonneg hc_pos.le _
    rw [sum_pow_count_eq] at hmarkov
    have hpow : ((Z.card : ℝ) * c + ((Fintype.card (Fin n → F) - Z.card : ℕ) : ℝ)) ^ M ≤
        (q ^ n * Real.exp (δ / 4)) ^ M := by
      refine pow_le_pow_left₀ ?_ hstep M
      positivity
    have hmain : (Bad.card : ℝ) * c ^ ((M : ℝ) * δ) ≤
        (q ^ n) ^ M * Real.exp ((M : ℝ) * (δ / 4)) := by
      calc (Bad.card : ℝ) * c ^ ((M : ℝ) * δ)
          ≤ (q ^ n * Real.exp (δ / 4)) ^ M := hmarkov.trans hpow
        _ = (q ^ n) ^ M * (Real.exp (δ / 4)) ^ M := mul_pow _ _ _
        _ = (q ^ n) ^ M * Real.exp ((M : ℝ) * (δ / 4)) := by
            rw [← Real.exp_nat_mul]
    have hcrpow : c ^ ((M : ℝ) * δ) = Real.exp ((M : ℝ) * δ * Real.log c) := by
      rw [Real.rpow_def_of_pos hc_pos]
      ring_nf
    rw [hcrpow] at hmain
    have hdiv := (le_div_iff₀ (Real.exp_pos _)).mpr hmain
    calc (Bad.card : ℝ)
        ≤ (q ^ n) ^ M * Real.exp ((M : ℝ) * (δ / 4)) / Real.exp ((M : ℝ) * δ * Real.log c) := hdiv
      _ = (q ^ n) ^ M * (Real.exp ((M : ℝ) * (δ / 4)) / Real.exp ((M : ℝ) * δ * Real.log c)) := by
          ring
      _ = (q ^ n) ^ M * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4)) := by
          rw [← Real.exp_sub]
          congr 2
          ring

/-- Existence of an optimal-density hitting set generator for $n$-variate degree-$\le d$
polynomials over $\mathbb{F}_q$ (`thm:optimalHSG`, `main.tex:210-214`).
When $q \ge 16 d / \delta$ ($n, d \ge 1$, $0 < \delta$), there exists a nonempty finite seed space
$S$ and an HSG $H : S \to \mathbb{F}_q^n$ with density $1 - \delta$ and seed length
$\log_2 |S| \le 6 (d \log_2(\max(n, 2)) + \log_2(1/\delta) + 1)$. -/
theorem thm_optimalHSG_explicit_consts {F : Type*} [Field F] [Fintype F]
    {n d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1)
    (hq : 16 * (d : ℝ) / δ ≤ (Fintype.card F : ℝ)) :
    ∃ (M : ℕ) (_ : NeZero M) (H : Fin M → (Fin n → F)),
      IsPolyHSG n d δ H ∧
      seedLength (Fin M) ≤
        6 * ((d : ℝ) * Real.logb 2 (max (n : ℝ) 2) + Real.logb 2 (1 / δ) + 1) := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨1, ⟨by omega⟩, fun _ _ ↦ 0, ?_, ?_⟩
    · rw [isPolyHSG_iff_card_filter]
      intro f _ _
      have hle : (Finset.univ.filter
          (fun y : Fin 1 ↦ MvPolynomial.eval (fun _ ↦ (0 : F)) f = 0)).card ≤
          Fintype.card (Fin 1) := Finset.card_le_univ _
      have h1 : ((Finset.univ.filter
          (fun y : Fin 1 ↦ MvPolynomial.eval (fun _ ↦ (0 : F)) f = 0)).card : ℝ) /
          (Fintype.card (Fin 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by simp)]
        exact_mod_cast hle
      exact h1.trans hδ1
    · have hseed : seedLength (Fin 1) = 0 := by
        simp [seedLength_eq_logb]
      rw [hseed]
      have hδeq : δ = 1 := le_antisymm hδ_le hδ1
      rw [hδeq, div_one, Real.logb_one, add_zero]
      have hlog_n : 1 ≤ Real.logb 2 (max (n : ℝ) 2) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
        simp
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
  · push Not at hδ1
    set q : ℝ := (Fintype.card F : ℝ)
    have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    set D : ℕ := (boundedMonomials n d).card
    have hD_pos : 0 < D := card_boundedMonomials_pos n d
    have hD_le : D ≤ (n + 1) ^ d := card_boundedMonomials_le n d
    set M : ℕ := Nat.ceil ((D : ℝ) * 8 * (d : ℝ) / δ ^ 2) + 1
    have hM_pos : 0 < M := Nat.succ_pos _
    have : NeZero M := ⟨hM_pos.ne'⟩
    -- Union bound over all nonzero polynomials of degree ≤ d
    let PolySet := {f : MvPolynomial (Fin n) F // f.totalDegree ≤ d}
    have : Finite PolySet := Finite.of_injective _ (polyCoeffEquiv F n d).injective
    let _ : Fintype PolySet := Fintype.ofFinite PolySet
    have hcard_poly : (Fintype.card PolySet : ℝ) ≤ q ^ D := by
      have h := card_lowDegPolys_le F n d
      rw [Nat.card_eq_fintype_card] at h
      calc (Fintype.card PolySet : ℝ) ≤ ((Fintype.card F ^ D : ℕ) : ℝ) := by exact_mod_cast h
        _ = q ^ D := by simp [q]
    set c : ℝ := δ * q / (4 * (d : ℝ))
    have hc_ge : 4 ≤ c := by
      dsimp [c]
      rw [le_div_iff₀ (by positivity)]
      have hq' : 16 * (d : ℝ) ≤ q * δ := (div_le_iff₀ hδ).mp hq
      linarith
    have hc_pos : 0 < c := by linarith
    have hlogc_ge : (5 / 4 : ℝ) ≤ Real.log c := by
      have hlog2 : (0.693 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hlog4' : 2 * Real.log 2 = Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        ring
      have hlc : Real.log 4 ≤ Real.log c := Real.log_le_log (by norm_num) hc_ge
      linarith
    have hcoef_pos : 1 ≤ Real.log c - 1 / 4 := by linarith
    have hcoef_half : (1 / 2 : ℝ) * Real.log c ≤ Real.log c - 1 / 4 := by linarith
    have hM_gt : (D : ℝ) * 8 * (d : ℝ) / δ ^ 2 < (M : ℝ) := by
      dsimp [M]
      push_cast
      linarith [Nat.le_ceil ((D : ℝ) * 8 * (d : ℝ) / δ ^ 2)]
    have hexp_lt : (q ^ D) *
        Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4)) < 1 := by
      have hlog_ineq : (D : ℝ) * Real.log q < (M : ℝ) * δ * (Real.log c - 1 / 4) := by
        by_cases hbig : (4 * (d : ℝ) / δ) ^ 2 ≤ q
        · have hc_sqrt : Real.sqrt q ≤ c := by
            have h1 : 4 * (d : ℝ) / δ ≤ Real.sqrt q := by
              rw [Real.le_sqrt (by positivity) hq_pos.le]
              exact hbig
            have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
            dsimp [c]
            rw [le_div_iff₀ (by positivity)]
            have h2 : Real.sqrt q * (4 * (d : ℝ)) ≤ q * δ := by
              have h3 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg q)
              have h4 : Real.sqrt q * (4 * (d : ℝ) / δ) = Real.sqrt q * (4 * (d : ℝ)) / δ := by
                ring
              rw [h4, div_le_iff₀ hδ, hsq] at h3
              exact h3
            linarith
          have hlogc_big : (1 / 2 : ℝ) * Real.log q ≤ Real.log c := by
            have h := Real.log_le_log (Real.sqrt_pos.mpr hq_pos) hc_sqrt
            rw [Real.log_sqrt hq_pos.le] at h
            linarith
          have hquarter : (1 / 4 : ℝ) * Real.log q ≤ Real.log c - 1 / 4 := by linarith
          have hMd : 4 * (D : ℝ) < (M : ℝ) * δ := by
            have h1 : (D : ℝ) * 8 * (d : ℝ) / δ < (M : ℝ) * δ := by
              have := mul_lt_mul_of_pos_right hM_gt hδ
              have hsimp : (D : ℝ) * 8 * (d : ℝ) / δ ^ 2 * δ = (D : ℝ) * 8 * (d : ℝ) / δ := by
                field_simp [hδ.ne']
              linarith
            have h2 : 4 * (D : ℝ) ≤ (D : ℝ) * 8 * (d : ℝ) / δ := by
              rw [le_div_iff₀ hδ]
              have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
              have hD_nn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
              nlinarith
            linarith
          have hlogq_pos : 0 < Real.log q := by
            apply Real.log_pos
            have h16 : (16 : ℝ) ≤ q := by
              have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
              have : 16 ≤ 16 * (d : ℝ) / δ := by
                rw [le_div_iff₀ hδ]; nlinarith
              linarith
            linarith
          nlinarith
        · push Not at hbig
          have hlogq_le : Real.log q ≤ 8 * (d : ℝ) / δ := by
            have h1 : Real.log q ≤ Real.log ((4 * (d : ℝ) / δ) ^ 2) :=
              Real.log_le_log hq_pos hbig.le
            rw [Real.log_pow] at h1
            have h2 : Real.log (4 * (d : ℝ) / δ) ≤ 4 * (d : ℝ) / δ := by
              linarith [Real.log_le_sub_one_of_pos (show 0 < 4 * (d : ℝ) / δ by positivity)]
            push_cast at h1
            have hmul : 2 * (4 * (d : ℝ) / δ) = 8 * (d : ℝ) / δ := by ring
            linarith
          have hMd : (D : ℝ) * (8 * (d : ℝ) / δ) < (M : ℝ) * δ := by
            have := mul_lt_mul_of_pos_right hM_gt hδ
            have hsimp : (D : ℝ) * 8 * (d : ℝ) / δ ^ 2 * δ = (D : ℝ) * (8 * (d : ℝ) / δ) := by
              field_simp [hδ.ne']
            linarith
          have hD_nn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
          have hDL : (D : ℝ) * Real.log q ≤ (D : ℝ) * (8 * (d : ℝ) / δ) :=
            mul_le_mul_of_nonneg_left hlogq_le hD_nn
          have hMd_pos : 0 < (M : ℝ) * δ := mul_pos (Nat.cast_pos.mpr hM_pos) hδ
          nlinarith
      have hqD : q ^ D = Real.exp ((D : ℝ) * Real.log q) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos, mul_comm]
      rw [hqD, ← Real.exp_add, Real.exp_lt_one_iff]
      linarith
    -- Existence of a good H by union bound
    let BadAll : Finset (Fin M → (Fin n → F)) :=
      (Finset.univ : Finset PolySet).biUnion fun p ↦
        if p.1 = 0 then ∅
        else Finset.univ.filter (fun H : Fin M → (Fin n → F) ↦
          δ < ((Finset.univ.filter (fun y : Fin M ↦ MvPolynomial.eval (H y) p.1 = 0)).card : ℝ) /
            (M : ℝ))
    have hBadAll_lt : (BadAll.card : ℝ) < ((q ^ n) ^ M) := by
      have hle1 : (BadAll.card : ℝ) ≤
          ∑ p : PolySet, ((if p.1 = 0 then (∅ : Finset (Fin M → (Fin n → F)))
            else Finset.univ.filter (fun H : Fin M → (Fin n → F) ↦
              δ < ((Finset.univ.filter
                (fun y : Fin M ↦ MvPolynomial.eval (H y) p.1 = 0)).card : ℝ) /
                (M : ℝ))).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have hle2 : ∑ p : PolySet, ((if p.1 = 0 then (∅ : Finset (Fin M → (Fin n → F)))
            else Finset.univ.filter (fun H : Fin M → (Fin n → F) ↦
              δ < ((Finset.univ.filter
                (fun y : Fin M ↦ MvPolynomial.eval (H y) p.1 = 0)).card : ℝ) /
                (M : ℝ))).card : ℝ) ≤
          ∑ _p : PolySet, ((q ^ n) ^ M *
            Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4))) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        split_ifs with hp0
        · simp only [Finset.card_empty, Nat.cast_zero]; positivity
        · exact prob_bad_hsg_le hδ hd hq hp0 p.2
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle2
      have hle3 : (Fintype.card PolySet : ℝ) *
          ((q ^ n) ^ M * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4))) ≤
          (q ^ n) ^ M * (q ^ D * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4))) := by
        have hpos : 0 ≤ (q ^ n) ^ M * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4)) := by
          positivity
        calc (Fintype.card PolySet : ℝ) *
              ((q ^ n) ^ M * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4)))
            ≤ (q ^ D) * ((q ^ n) ^ M * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4))) :=
              mul_le_mul_of_nonneg_right hcard_poly hpos
          _ = (q ^ n) ^ M * (q ^ D * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4))) := by ring
      have hqnM_pos : 0 < (q ^ n) ^ M := pow_pos (pow_pos hq_pos n) M
      calc (BadAll.card : ℝ)
          ≤ (q ^ n) ^ M * (q ^ D * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4))) :=
            (hle1.trans hle2).trans hle3
        _ < (q ^ n) ^ M * 1 := mul_lt_mul_of_pos_left hexp_lt hqnM_pos
        _ = (q ^ n) ^ M := mul_one _
    have hcard_all : Fintype.card (Fin M → (Fin n → F)) = ((Fintype.card F) ^ n) ^ M := by
      simp [Fintype.card_pi]
    have hBadAll_lt_univ : BadAll.card < (Finset.univ : Finset (Fin M → (Fin n → F))).card := by
      rw [Finset.card_univ, hcard_all]
      have h1 : (BadAll.card : ℝ) < (((Fintype.card F ^ n) ^ M : ℕ) : ℝ) := by
        simpa [q] using hBadAll_lt
      exact_mod_cast h1
    obtain ⟨H, -, hH_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBadAll_lt_univ
    refine ⟨M, inferInstance, H, ?_, ?_⟩
    · rw [isPolyHSG_iff_card_filter]
      intro f hf hdeg
      have hnot : ¬ δ < ((Finset.univ.filter
          (fun y : Fin M ↦ MvPolynomial.eval (H y) f = 0)).card : ℝ) / (M : ℝ) := by
        intro hlt
        apply hH_not_bad
        refine Finset.mem_biUnion.mpr ⟨⟨f, hdeg⟩, Finset.mem_univ _, ?_⟩
        simp only [hf, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt
      simpa [Fintype.card_fin] using not_lt.mp hnot
    · -- Seed length bound
      rw [seedLength_eq_logb, Fintype.card_fin]
      have hM_le : (M : ℝ) ≤ ((n + 1 : ℝ) ^ d) * 16 * (d : ℝ) / δ ^ 2 := by
        have h1 : (M : ℝ) ≤ (D : ℝ) * 8 * (d : ℝ) / δ ^ 2 + 2 := by
          dsimp [M]
          push_cast
          linarith [Nat.ceil_lt_add_one (show 0 ≤ (D : ℝ) * 8 * (d : ℝ) / δ ^ 2 by positivity)]
        have hD_leR : (D : ℝ) ≤ (n + 1 : ℝ) ^ d := by exact_mod_cast hD_le
        have h2 : (D : ℝ) * 8 * (d : ℝ) / δ ^ 2 ≤ ((n + 1 : ℝ) ^ d) * 8 * (d : ℝ) / δ ^ 2 := by
          gcongr
        have h3 : (2 : ℝ) ≤ ((n + 1 : ℝ) ^ d) * 8 * (d : ℝ) / δ ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have hpow1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ d := one_le_pow₀ (by linarith)
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
          have hmul1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ d * (d : ℝ) :=
            one_le_mul_of_one_le_of_one_le hpow1 hd1
          have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
          have h8 : 8 * ((n + 1 : ℝ) ^ d * (d : ℝ)) = ((n + 1 : ℝ) ^ d) * 8 * (d : ℝ) := by ring
          linarith
        have hsum : ((n + 1 : ℝ) ^ d) * 8 * (d : ℝ) / δ ^ 2 +
            ((n + 1 : ℝ) ^ d) * 8 * (d : ℝ) / δ ^ 2 =
            ((n + 1 : ℝ) ^ d) * 16 * (d : ℝ) / δ ^ 2 := by ring
        linarith
      have hlogM : Real.logb 2 (M : ℝ) ≤
          Real.logb 2 (((n + 1 : ℝ) ^ d) * 16 * (d : ℝ) / δ ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hM_pos) hM_le
      have hlog_expand : Real.logb 2 (((n + 1 : ℝ) ^ d) * 16 * (d : ℝ) / δ ^ 2) =
          (d : ℝ) * Real.logb 2 (n + 1 : ℝ) + 4 + Real.logb 2 (d : ℝ) +
            2 * Real.logb 2 (1 / δ) := by
        have hnp : (0 : ℝ) < n + 1 := by positivity
        rw [Real.logb_div (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by norm_num),
          Real.logb_pow, Real.logb_pow,
          show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num),
          Real.logb_div one_ne_zero hδ.ne', Real.logb_one, zero_sub]
        ring
      rw [hlog_expand] at hlogM
      have hlog_n1 : Real.logb 2 (n + 1 : ℝ) ≤ 2 * Real.logb 2 (max (n : ℝ) 2) := by
        have hle : (n + 1 : ℝ) ≤ (max (n : ℝ) 2) ^ (2 : ℕ) := by
          rcases le_total (n : ℝ) 2 with h | h
          · rw [max_eq_right h]; nlinarith
          · rw [max_eq_left h]; nlinarith
        calc Real.logb 2 (n + 1 : ℝ)
            ≤ Real.logb 2 ((max (n : ℝ) 2) ^ (2 : ℕ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
          _ = 2 * Real.logb 2 (max (n : ℝ) 2) := by rw [Real.logb_pow]; ring
      have hlog_d : Real.logb 2 (d : ℝ) ≤ (d : ℝ) := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) hd_pos]
        rw [Real.rpow_natCast]
        exact_mod_cast Nat.lt_two_pow_self.le
      have hlog_m2 : 1 ≤ Real.logb 2 (max (n : ℝ) 2) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
        simp
      have hlog_δ_nn : 0 ≤ Real.logb 2 (1 / δ) := by
        apply Real.logb_nonneg (by norm_num)
        rw [one_le_div hδ]
        exact hδ1.le
      nlinarith

/-- Theorem 2.3 (`thm:optimalHSG`, `main.tex:210-214`): there exist absolute constants $C, C' > 0$
such that for any $n, d \ge 1$, any finite field $\mathbb{F}_q$, and any $0 < \delta \le 1$ with
$q \ge C d / \delta$, there exists an HSG for $n$-variate polynomials of degree at most $d$ over
$\mathbb{F}_q$ with density $1 - \delta$ and seed length
$\le C' (d \log_2(\max(n, 2)) + \log_2(1/\delta) + 1)$. -/
theorem thm_optimalHSG :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (F : Type*) [Field F] [Fintype F] (n d : ℕ), 1 ≤ d →
        ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → C * (d : ℝ) / δ ≤ (Fintype.card F : ℝ) →
          ∃ (M : ℕ) (_ : NeZero M) (H : Fin M → (Fin n → F)),
            IsPolyHSG n d δ H ∧
            seedLength (Fin M) ≤
              C' * ((d : ℝ) * Real.logb 2 (max (n : ℝ) 2) + Real.logb 2 (1 / δ) + 1) := by
  refine ⟨16, 6, by norm_num, by norm_num, fun F _ _ n d hd δ hδ hδ1 hq ↦ ?_⟩
  exact thm_optimalHSG_explicit_consts hd hδ hδ1 hq

end Papers.arxiv_2402_11915
