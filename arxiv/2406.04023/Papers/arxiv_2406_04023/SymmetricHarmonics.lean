module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04023.OrbitReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Degree-$4$ and Degree-$6$ Harmonic Orbit Reductions

Proves that for any harmonic polynomial $f$ of degree $4$ ($n \ge 2$) or degree $6$ ($n \ge 3$),
the sum of $f$ over any generalized regular hyperoctahedron $\mathcal{I}_k^n$ is proportional to
that of the canonical fully symmetric test polynomials $f_{4,2}^{g_0}$ and $f_{6,3}^{g_0}$:
- `sum_genHyperoctahedron_harmonic_four`
- `sum_genHyperoctahedron_harmonic_six`
-/

@[expose] public section

open Finset MvPolynomial TauCeti
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2406_04023

private lemma sum_genHyperoctahedron_X_pow_four_eq {n k : ℕ} (i j : Fin n) :
    ∑ x ∈ genHyperoctahedron n k, evalVec ((X i : MvPolynomial (Fin n) ℝ) ^ 4) x =
      ∑ x ∈ genHyperoctahedron n k, evalVec ((X j : MvPolynomial (Fin n) ℝ) ^ 4) x := by
  have hm : Finsupp.single j 4 = (Finsupp.single i 4).mapDomain (Equiv.swap i j) := by
    rw [Finsupp.mapDomain_single, Equiv.swap_apply_left]
  have h1 : (X i : MvPolynomial (Fin n) ℝ) ^ 4 = monomial (Finsupp.single i 4) 1 :=
    X_pow_eq_monomial
  have h2 : (X j : MvPolynomial (Fin n) ℝ) ^ 4 = monomial (Finsupp.single j 4) 1 :=
    X_pow_eq_monomial
  rw [h1, h2, hm]
  exact (sum_genHyperoctahedron_permCoord (Equiv.swap i j) (Finsupp.single i 4)).symm

private lemma coeff_pderiv_pderiv {n : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (l : Fin n) (b : Fin n →₀ ℕ) :
    (pderiv l (pderiv l f)).coeff b =
      f.coeff (b + Finsupp.single l 2) *
        (((b l + 2 : ℕ) : ℝ) * ((b l + 1 : ℕ) : ℝ)) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, map_sum, coeff_sum]
  have hmon : ∀ m ∈ f.support,
      (pderiv l (pderiv l (monomial m (f.coeff m)))).coeff b =
        if m = b + Finsupp.single l 2 then
          f.coeff m * (((b l + 2 : ℕ) : ℝ) * ((b l + 1 : ℕ) : ℝ))
        else 0 := by
    intro m _
    rw [pderiv_monomial, pderiv_monomial, coeff_monomial]
    by_cases hm : m = b + Finsupp.single l 2
    · rw [hm]
      have hsub : b + Finsupp.single l 2 - Finsupp.single l 1 - Finsupp.single l 1 = b := by
        ext j
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hjl : l = j <;> simp [hjl]
      have hl1 : (b + Finsupp.single l 2 - Finsupp.single l 1 : Fin n →₀ ℕ) l = b l + 1 := by
        rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same]
        omega
      rw [hsub, hl1, Finsupp.add_apply, Finsupp.single_eq_same]
      simp only [↓reduceIte]
      ring
    · simp only [hm, ↓reduceIte]
      by_cases hml0 : m l = 0
      · simp [hml0]
      · by_cases hml1 : m l = 1
        · have h1 : (m - Finsupp.single l 1 : Fin n →₀ ℕ) l = 0 := by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hml1]
          simp [h1]
        · have hne : m - Finsupp.single l 1 - Finsupp.single l 1 ≠ b := by
            intro heq
            apply hm
            ext j
            have hj := DFunLike.congr_fun heq j
            simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hj ⊢
            by_cases hjl : j = l
            · rw [hjl] at hj ⊢; simp at hj ⊢; omega
            · simp [Ne.symm hjl] at hj ⊢; omega
          simp [hne]
  rw [Finset.sum_congr rfl hmon]
  by_cases hmem : b + Finsupp.single l 2 ∈ f.support
  · rw [Finset.sum_eq_single (b + Finsupp.single l 2)]
    · simp
    · intro m _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot hmem)
  · have hc0 : f.coeff (b + Finsupp.single l 2) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hc0, zero_mul]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp [show m ≠ b + Finsupp.single l 2 from fun h ↦ hmem (h ▸ hm)]

private lemma sum_genHyperoctahedron_X_sq_mul_sq_eq {n k : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    ∑ x ∈ genHyperoctahedron n k,
        evalVec (monomial (Finsupp.single i₁ 2 + Finsupp.single j₁ 2) 1) x =
      ∑ x ∈ genHyperoctahedron n k,
        evalVec (monomial (Finsupp.single i₂ 2 + Finsupp.single j₂ 2) 1) x := by
  have hex : ∃ σ : Equiv.Perm (Fin n), σ i₁ = i₂ ∧ σ j₁ = j₂ := by
    by_cases hi : i₁ = i₂
    · subst hi
      refine ⟨Equiv.swap j₁ j₂, ?_, Equiv.swap_apply_left j₁ j₂⟩
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · let σ₁ := Equiv.swap i₁ i₂
      have hσ₁j : σ₁ j₁ ≠ i₂ := fun h ↦
        h₁.symm (σ₁.injective (h.trans (Equiv.swap_apply_left i₁ i₂).symm))
      refine ⟨σ₁.trans (Equiv.swap (σ₁ j₁) j₂), ?_, ?_⟩
      · simp only [Equiv.trans_apply, σ₁, Equiv.swap_apply_left]
        rw [Equiv.swap_apply_of_ne_of_ne hσ₁j.symm h₂]
      · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  rcases hex with ⟨σ, hσi, hσj⟩
  have hm : Finsupp.single i₂ 2 + Finsupp.single j₂ 2 =
      (Finsupp.single i₁ 2 + Finsupp.single j₁ 2).mapDomain σ := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single, hσi, hσj]
  rw [hm]
  exact (sum_genHyperoctahedron_permCoord σ (Finsupp.single i₁ 2 + Finsupp.single j₁ 2)).symm

private lemma prod_single_pow {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (k : ℕ) :
    ((Finsupp.single i k).prod fun j e ↦ x.ofLp j ^ e) = x.ofLp i ^ k :=
  Finsupp.prod_single_index (pow_zero (x.ofLp i))

private lemma polyF42_eq :
    polyF42 = X 0 ^ 4 - 6 * X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4 := rfl

/-- For $n \ge 2$ and any degree-$4$ harmonic polynomial $f$, the orbit sum of $f$ over
$\mathcal{I}_k^n$ is proportional to that of $f_{4,2}^{g_0}$ with factor
$\frac{1}{2} \sum_i \mathrm{coeff}_{x_i^4}(f)$. -/
theorem sum_genHyperoctahedron_harmonic_four {n k : ℕ} (hn : 2 ≤ n)
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubmodule (Fin n) ℝ 4) :
    let g₀ : StrictMonoEmb n 2 :=
      ⟨![⟨0, by omega⟩, ⟨1, by omega⟩], by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def]⟩
    ∑ x ∈ genHyperoctahedron n k, evalVec f x =
      ((∑ i : Fin n, f.coeff (Finsupp.single i 4)) / 2) *
        ∑ x ∈ genHyperoctahedron n k, evalVec (embedMonotone polyF42 g₀) x := by
  intro g₀
  obtain ⟨hhom, hlap⟩ := mem_harmonicSubmodule_iff.mp hf
  have hdeg : ∀ m ∈ f.support, ∑ i : Fin n, m i = 4 := fun m hm ↦ by
    have h := hhom (Finsupp.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  let A₄ : ℝ :=
    ∑ x ∈ genHyperoctahedron n k, evalVec ((X (g₀.1 0) : MvPolynomial (Fin n) ℝ) ^ 4) x
  let B₄ : ℝ :=
    ∑ x ∈ genHyperoctahedron n k,
      evalVec (monomial (Finsupp.single (g₀.1 0) 2 + Finsupp.single (g₀.1 1) 2) 1) x
  have h01 : g₀.1 0 ≠ g₀.1 1 := g₀.2.injective.ne (by decide)
  have hf42 : ∑ x ∈ genHyperoctahedron n k, evalVec (embedMonotone polyF42 g₀) x =
      2 * (A₄ - 3 * B₄) := by
    have heval : ∀ x : EuclideanSpace ℝ (Fin n),
        evalVec (embedMonotone polyF42 g₀) x =
          evalVec ((X (g₀.1 0) : MvPolynomial (Fin n) ℝ) ^ 4) x -
            6 * evalVec (monomial (Finsupp.single (g₀.1 0) 2 + Finsupp.single (g₀.1 1) 2) 1) x +
            evalVec ((X (g₀.1 1) : MvPolynomial (Fin n) ℝ) ^ 4) x := by
      intro x
      have hlhs : evalVec (embedMonotone polyF42 g₀) x =
          (x.ofLp (g₀.1 0)) ^ 4 - 6 * ((x.ofLp (g₀.1 0)) ^ 2 * (x.ofLp (g₀.1 1)) ^ 2) +
            (x.ofLp (g₀.1 1)) ^ 4 := by
        simp only [polyF42_eq, evalVec_embedMonotone, map_add, map_sub, map_mul, map_pow,
          map_ofNat, eval_X]
        ring
      rw [hlhs]
      simp only [evalVec_def, eval_pow, eval_X, eval_monomial, one_mul]
      rw [Finsupp.prod_add_index (by simp) (by intros; exact pow_add _ _ _)]
      simp only [prod_single_pow]
    simp only [heval, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_genHyperoctahedron_X_pow_four_eq (k := k) (g₀.1 1) (g₀.1 0)]
    change A₄ - 6 * B₄ + A₄ = 2 * (A₄ - 3 * B₄)
    ring
  have hshape : ∀ m ∈ f.support,
      (∃ i : Fin n, m i % 2 = 1) ∨
      (∃ i : Fin n, m = Finsupp.single i 4) ∨
      (∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        m = ∑ i ∈ S, Finsupp.single i 2) := by
    intro m hm
    by_cases hodd : ∃ i : Fin n, m i % 2 = 1
    · exact Or.inl hodd
    · right
      push Not at hodd
      have hev : ∀ i : Fin n, m i % 2 = 0 := fun i ↦ by have := hodd i; omega
      have hm4 := hdeg m hm
      by_cases hfour : ∃ i : Fin n, m i = 4
      · rcases hfour with ⟨i, hi4⟩
        left
        refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; simp [hi4]
        · have hle : m i + m j ≤ 4 := by
            rw [← hm4]
            exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji)
          simp [hji]; omega
      · right
        push Not at hfour
        have hle2 : ∀ i : Fin n, m i ≤ 2 := fun i ↦ by
          have hle : m i ≤ 4 := by
            rw [← hm4]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have := hev i; have := hfour i; omega
        let S := Finset.univ.filter fun i : Fin n ↦ m i ≠ 0
        have hmi2 : ∀ i ∈ S, m i = 2 := fun i hi ↦ by
          have hne : m i ≠ 0 := (Finset.mem_filter.mp hi).2
          have := hev i; have := hle2 i; omega
        have hsumS : ∑ i ∈ S, m i = 4 := by
          rw [← hm4]
          exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            exact hi
        have hScard : S.card = 2 := by
          have h1 : ∑ i ∈ S, m i = S.card * 2 := by
            rw [Finset.sum_congr rfl hmi2, Finset.sum_const, smul_eq_mul]
          omega
        refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩,
          Finsupp.ext fun j ↦ ?_⟩
        rw [Finset.sum_apply']
        by_cases hjS : j ∈ S
        · rw [hmi2 j hjS, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij]
          · intro hnot; exact False.elim (hnot hjS)
        · have hmj0 : m j = 0 := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjS
            exact hjS
          rw [hmj0]
          symm
          refine Finset.sum_eq_zero fun i hiS ↦ ?_
          have hij : j ≠ i := fun h ↦ hjS (h ▸ hiS)
          simp [hij]
  let coeffA : ℝ := ∑ i : Fin n, f.coeff (Finsupp.single i 4)
  let coeffB : ℝ := ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
    f.coeff (∑ i ∈ S, Finsupp.single i 2)
  have hsum_f : ∑ x ∈ genHyperoctahedron n k, evalVec f x = A₄ * coeffA + B₄ * coeffB := by
    conv_lhs => rw [f.as_sum]
    simp only [evalVec_def, map_sum, Finset.sum_comm (s := genHyperoctahedron n k)]
    have hsplit : ∀ m ∈ f.support,
        (∑ x ∈ genHyperoctahedron n k, eval (fun j ↦ x j) (monomial m (f.coeff m))) =
          (∑ i : Fin n, if m = Finsupp.single i 4 then A₄ * f.coeff m else 0) +
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            if m = ∑ i ∈ S, Finsupp.single i 2 then B₄ * f.coeff m else 0) := by
      intro m hm
      rcases hshape m hm with ⟨i, hi⟩ | ⟨i, rfl⟩ | ⟨S, hS, rfl⟩
      · have h0 := sum_genHyperoctahedron_monomial_of_odd (k := k) i (f.coeff m) hi
        simp only [evalVec_def] at h0
        have hs1 : (∑ j : Fin n, if m = Finsupp.single j 6 then A₄ * f.coeff m else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hmj
          · subst hmj; by_cases hij : i = j <;> simp [hij] at hi
          · rfl
        have hs1' : (∑ j : Fin n, if m = Finsupp.single j 4 then A₄ * f.coeff m else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hmj
          · subst hmj; by_cases hij : i = j <;> simp [hij] at hi
          · rfl
        have hs2 : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            if m = ∑ l ∈ S, Finsupp.single l 2 then B₄ * f.coeff m else 0) = 0 := by
          refine Finset.sum_eq_zero fun S _ ↦ ?_
          split_ifs with hmS
          · subst hmS
            have hev_i : (∑ l ∈ S, Finsupp.single l 2) i % 2 = 0 := by
              rw [Finset.sum_apply', Finset.sum_nat_mod]
              have hterm : ∀ l ∈ S, (Finsupp.single l 2) i % 2 = 0 := fun l _ ↦ by
                by_cases hli : l = i <;> simp [hli]
              rw [Finset.sum_congr rfl hterm]
              simp
            omega
          · rfl
        rw [h0, hs1', hs2, add_zero]
      · have hmon : monomial (Finsupp.single i 4) (f.coeff (Finsupp.single i 4)) =
            C (f.coeff (Finsupp.single i 4)) * (X i : MvPolynomial (Fin n) ℝ) ^ 4 := by
          rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
        have hval : (∑ x ∈ genHyperoctahedron n k,
            eval (fun j ↦ x j) (monomial (Finsupp.single i 4) (f.coeff (Finsupp.single i 4)))) =
            A₄ * f.coeff (Finsupp.single i 4) := by
          rw [hmon]
          simp only [eval_mul, eval_C, ← Finset.mul_sum]
          have hswap := sum_genHyperoctahedron_X_pow_four_eq (k := k) i (g₀.1 0)
          dsimp only [A₄]
          simp only [evalVec_def] at hswap ⊢
          rw [hswap, mul_comm]
        rw [hval]
        have h1 : (∑ j : Fin n,
            if Finsupp.single i 4 = Finsupp.single j 4 then
              A₄ * f.coeff (Finsupp.single i 4) else 0) =
            A₄ * f.coeff (Finsupp.single i 4) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            have hne : Finsupp.single i 4 ≠ Finsupp.single j 4 := fun h ↦
              hji ((Finsupp.single_left_inj (by decide : (4 : ℕ) ≠ 0)).mp h.symm)
            simp [hne]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
        have h2 : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            if Finsupp.single i 4 = ∑ l ∈ S, Finsupp.single l 2 then
              B₄ * f.coeff (Finsupp.single i 4) else 0) = 0 := by
          refine Finset.sum_eq_zero fun S _ ↦ ?_
          split_ifs with heq
          · have hi_lhs : (Finsupp.single i 4) i = 4 := Finsupp.single_eq_same
            let fS : Fin n →₀ ℕ := ∑ l ∈ S, Finsupp.single l 2
            have hi_rhs : fS i ≤ 2 := by
              dsimp only [fS]
              rw [Finset.sum_apply']
              by_cases hiS : i ∈ S
              · rw [Finset.sum_eq_single i]
                · simp
                · intro l _ hli; simp [hli]
                · intro hnot; exact False.elim (hnot hiS)
              · have : ∑ l ∈ S, (Finsupp.single l 2) i = 0 :=
                  Finset.sum_eq_zero fun l hl ↦ by
                    simp [show i ≠ l from fun h ↦ hiS (h ▸ hl)]
                omega
            have hii := DFunLike.congr_fun heq i
            change (Finsupp.single i 4) i = fS i at hii
            omega
          · rfl
        rw [h1, h2, add_zero]
      · obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hS
        rcases Finset.card_eq_two.mp hScard with ⟨i₁, i₂, hne12, rfl⟩
        have hpair : ∑ l ∈ ({i₁, i₂} : Finset (Fin n)), Finsupp.single l 2 =
            Finsupp.single i₁ 2 + Finsupp.single i₂ 2 := Finset.sum_pair hne12
        have hmon : monomial (Finsupp.single i₁ 2 + Finsupp.single i₂ 2)
            (f.coeff (Finsupp.single i₁ 2 + Finsupp.single i₂ 2)) =
            C (f.coeff (Finsupp.single i₁ 2 + Finsupp.single i₂ 2)) *
              monomial (Finsupp.single i₁ 2 + Finsupp.single i₂ 2) 1 := by
          rw [C_mul_monomial, mul_one]
        have hval : (∑ x ∈ genHyperoctahedron n k,
            eval (fun j ↦ x j) (monomial (∑ l ∈ ({i₁, i₂} : Finset (Fin n)), Finsupp.single l 2)
              (f.coeff (∑ l ∈ ({i₁, i₂} : Finset (Fin n)), Finsupp.single l 2)))) =
            B₄ * f.coeff (∑ l ∈ ({i₁, i₂} : Finset (Fin n)), Finsupp.single l 2) := by
          rw [hpair, hmon]
          simp only [eval_mul, eval_C, ← Finset.mul_sum]
          have hswap := sum_genHyperoctahedron_X_sq_mul_sq_eq (k := k) hne12 h01
          dsimp only [B₄]
          simp only [evalVec_def] at hswap ⊢
          rw [hswap, mul_comm]
        rw [hval]
        have h1 : (∑ j : Fin n,
            if (∑ l ∈ ({i₁, i₂} : Finset (Fin n)), Finsupp.single l 2) = Finsupp.single j 4 then
              A₄ * f.coeff (∑ l ∈ ({i₁, i₂} : Finset (Fin n)), Finsupp.single l 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with heq
          · have hj_rhs : (Finsupp.single j 4) j = 4 := Finsupp.single_eq_same
            have hj_lhs : (Finsupp.single i₁ 2 + Finsupp.single i₂ 2 : Fin n →₀ ℕ) j ≤ 2 := by
              rw [Finsupp.add_apply]
              by_cases hj1 : j = i₁ <;> by_cases hj2 : j = i₂ <;> simp [hj1, hj2, hne12]
            rw [hpair] at heq
            have hjj := DFunLike.congr_fun heq j
            omega
          · rfl
        have h2 : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            if (∑ l ∈ ({i₁, i₂} : Finset (Fin n)), Finsupp.single l 2) =
                ∑ l ∈ S, Finsupp.single l 2 then
              B₄ * f.coeff (∑ l ∈ ({i₁, i₂} : Finset (Fin n)), Finsupp.single l 2) else 0) =
            B₄ * f.coeff (∑ l ∈ ({i₁, i₂} : Finset (Fin n)), Finsupp.single l 2) := by
          rw [Finset.sum_eq_single ({i₁, i₂} : Finset (Fin n))]
          · simp
          · intro S _ hSne
            split_ifs with heq
            · exfalso
              apply hSne
              ext j
              have hj := DFunLike.congr_fun heq j
              rw [hpair, Finset.sum_apply', Finsupp.add_apply] at hj
              by_cases hj1 : j = i₁
              · subst hj1
                simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne12, add_zero] at hj
                have hjS : j ∈ S := by
                  by_contra hnot
                  have : ∑ l ∈ S, (Finsupp.single l 2) j = 0 :=
                    Finset.sum_eq_zero fun l hl ↦ by
                      simp [show j ≠ l from fun h ↦ hnot (h ▸ hl)]
                  omega
                simp [hjS]
              · by_cases hj2 : j = i₂
                · subst hj2
                  simp only [Finsupp.single_eq_of_ne (Ne.symm hne12), Finsupp.single_eq_same,
                    zero_add] at hj
                  have hjS : j ∈ S := by
                    by_contra hnot
                    have : ∑ l ∈ S, (Finsupp.single l 2) j = 0 :=
                      Finset.sum_eq_zero fun l hl ↦ by
                        simp [show j ≠ l from fun h ↦ hnot (h ▸ hl)]
                    omega
                  simp [hjS]
                · simp only [Finsupp.single_eq_of_ne hj1, Finsupp.single_eq_of_ne hj2,
                    add_zero] at hj
                  have hjS : j ∉ S := by
                    intro hin
                    rw [Finset.sum_eq_single j] at hj
                    · simp at hj
                    · intro l _ hlj; simp [hlj]
                    · intro hnot; exact False.elim (hnot hin)
                  simp [hj1, hj2, hjS]
            · rfl
          · intro hnot; exact False.elim (hnot hS)
        rw [h1, h2, zero_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_comm]
    have hA_part : (∑ i : Fin n, ∑ m ∈ f.support,
        if m = Finsupp.single i 4 then A₄ * f.coeff m else 0) = A₄ * coeffA := by
      simp only [coeffA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : Finsupp.single i 4 ∈ f.support
      · rw [Finset.sum_eq_single (Finsupp.single i 4)]
        · simp
        · intro m _ hne; simp [hne]
        · intro hnot; exact False.elim (hnot hi)
      · have hc0 : f.coeff (Finsupp.single i 4) = 0 := Finsupp.notMem_support_iff.mp hi
        rw [hc0, mul_zero]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hne : m ≠ Finsupp.single i 4 := fun h ↦ hi (h ▸ hm)
        simp [hne]
    have hB_part : (∑ m ∈ f.support, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
        if m = ∑ i ∈ S, Finsupp.single i 2 then B₄ * f.coeff m else 0) = B₄ * coeffB := by
      rw [Finset.sum_comm]
      simp only [coeffB, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hS : (∑ i ∈ S, Finsupp.single i 2) ∈ f.support
      · rw [Finset.sum_eq_single (∑ i ∈ S, Finsupp.single i 2)]
        · simp
        · intro m _ hne; simp [hne]
        · intro hnot; exact False.elim (hnot hS)
      · have hc0 : f.coeff (∑ i ∈ S, Finsupp.single i 2) = 0 := Finsupp.notMem_support_iff.mp hS
        rw [hc0, mul_zero]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hne : m ≠ ∑ i ∈ S, Finsupp.single i 2 := fun h ↦ hS (h ▸ hm)
        simp [hne]
    rw [hA_part, hB_part]
  have hrel : 12 * coeffA + 4 * coeffB = 0 := by
    have hlap_i : ∀ i : Fin n,
        12 * f.coeff (Finsupp.single i 4) +
          2 * ∑ j ∈ Finset.univ.erase i,
            f.coeff (Finsupp.single i 2 + Finsupp.single j 2) = 0 := by
      intro i
      have h0 : (laplacian f).coeff (Finsupp.single i 2) = 0 := by
        simp [hlap]
      rw [laplacian_apply, coeff_sum] at h0
      have hterm_l : ∀ l : Fin n,
          (pderiv l (pderiv l f)).coeff (Finsupp.single i 2) =
            if l = i then 12 * f.coeff (Finsupp.single i 4)
            else 2 * f.coeff (Finsupp.single i 2 + Finsupp.single l 2) := by
        intro l
        rw [coeff_pderiv_pderiv]
        by_cases hli : l = i
        · subst hli
          have hadd : Finsupp.single l 2 + Finsupp.single l 2 = Finsupp.single l 4 := by
            ext j; by_cases hjl : l = j <;> simp [hjl]
          simp [hadd]
          ring
        · simp only [hli, ↓reduceIte]
          have h0l : (Finsupp.single i 2) l = 0 := Finsupp.single_eq_of_ne hli
          rw [h0l]
          norm_num
          ring
      simp_rw [hterm_l] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
      simp only [↓reduceIte] at h0
      have herase : (∑ l ∈ Finset.univ.erase i,
          if l = i then 12 * f.coeff (Finsupp.single i 4)
          else 2 * f.coeff (Finsupp.single i 2 + Finsupp.single l 2)) =
          2 * ∑ j ∈ Finset.univ.erase i,
            f.coeff (Finsupp.single i 2 + Finsupp.single j 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        simp [(Finset.mem_erase.mp hl).1]
      rwa [herase] at h0
    have hsum_i : (∑ i : Fin n,
        (12 * f.coeff (Finsupp.single i 4) +
          2 * ∑ j ∈ Finset.univ.erase i,
            f.coeff (Finsupp.single i 2 + Finsupp.single j 2))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hlap_i i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_i
    have hdouble : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        f.coeff (Finsupp.single i 2 + Finsupp.single j 2)) = 2 * coeffB := by
      have hfib : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          f.coeff (Finsupp.single i 2 + Finsupp.single j 2)) =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ.erase i,
              if ({i, j} : Finset (Fin n)) = S then
                f.coeff (Finsupp.single i 2 + Finsupp.single j 2) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hmem : ({i, j} : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (Ne.symm hji)⟩
        rw [Finset.sum_eq_single ({i, j} : Finset (Fin n))]
        · simp
        · intro S _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot hmem)
      rw [hfib]
      dsimp only [coeffB]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨a, b, hab, rfl⟩
      rw [Finset.sum_pair hab, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hrest : (∑ i ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ.erase i,
          if ({i, j} : Finset (Fin n)) = {a, b} then
            f.coeff (Finsupp.single i 2 + Finsupp.single j 2) else 0) =
          f.coeff (Finsupp.single a 2 + Finsupp.single b 2) := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp [Finset.pair_comm, add_comm]
          · intro j _ hja
            split_ifs with heq
            · exfalso
              have hj_mem : j ∈ ({a, b} : Finset (Fin n)) := heq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
              rcases hj_mem with hja' | hjb'
              · exact hja hja'
              · subst hjb'
                have ha_mem : a ∈ ({j, j} : Finset (Fin n)) := heq ▸ by simp
                simp [hab] at ha_mem
            · rfl
          · intro hnot; exact False.elim (hnot (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩))
        · intro i hi hib
          have hia : i ≠ a := (Finset.mem_erase.mp hi).1
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with heq
          · exfalso
            have hi_mem : i ∈ ({a, b} : Finset (Fin n)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
            rcases hi_mem with rfl | rfl
            · exact hia rfl
            · exact hib rfl
          · rfl
        · intro hnot; exact False.elim (hnot (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩))
      have ha_term : (∑ j ∈ Finset.univ.erase a,
          if ({a, j} : Finset (Fin n)) = {a, b} then
            f.coeff (Finsupp.single a 2 + Finsupp.single j 2) else 0) =
          f.coeff (Finsupp.single a 2 + Finsupp.single b 2) := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb
          split_ifs with heq
          · exfalso
            have hj_mem : j ∈ ({a, b} : Finset (Fin n)) := heq ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
            rcases hj_mem with hja' | hjb'
            · subst hja'
              have hb_mem : b ∈ ({j, j} : Finset (Fin n)) := heq ▸ by simp
              simp [hab.symm] at hb_mem
            · exact hjb hjb'
          · rfl
        · intro hnot; exact False.elim (hnot (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩))
      rw [ha_term, hrest]
      ring
    rw [hdouble] at hsum_i
    change 12 * coeffA + 2 * (2 * coeffB) = 0 at hsum_i
    linarith
  rw [hsum_f, hf42]
  linear_combination (B₄ / 4) * hrel

private lemma sum_genHyperoctahedron_X_pow_six_eq {n k : ℕ} (i j : Fin n) :
    ∑ x ∈ genHyperoctahedron n k, evalVec ((X i : MvPolynomial (Fin n) ℝ) ^ 6) x =
      ∑ x ∈ genHyperoctahedron n k, evalVec ((X j : MvPolynomial (Fin n) ℝ) ^ 6) x := by
  have hm : Finsupp.single j 6 = (Finsupp.single i 6).mapDomain (Equiv.swap i j) := by
    rw [Finsupp.mapDomain_single, Equiv.swap_apply_left]
  have h1 : (X i : MvPolynomial (Fin n) ℝ) ^ 6 = monomial (Finsupp.single i 6) 1 :=
    X_pow_eq_monomial
  have h2 : (X j : MvPolynomial (Fin n) ℝ) ^ 6 = monomial (Finsupp.single j 6) 1 :=
    X_pow_eq_monomial
  rw [h1, h2, hm]
  exact (sum_genHyperoctahedron_permCoord (Equiv.swap i j) (Finsupp.single i 6)).symm

private lemma sum_genHyperoctahedron_X_four_sq_eq {n k : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    ∑ x ∈ genHyperoctahedron n k,
        evalVec (monomial (Finsupp.single i₁ 4 + Finsupp.single j₁ 2) 1) x =
      ∑ x ∈ genHyperoctahedron n k,
        evalVec (monomial (Finsupp.single i₂ 4 + Finsupp.single j₂ 2) 1) x := by
  have hex : ∃ σ : Equiv.Perm (Fin n), σ i₁ = i₂ ∧ σ j₁ = j₂ := by
    by_cases hi : i₁ = i₂
    · subst hi
      refine ⟨Equiv.swap j₁ j₂, ?_, Equiv.swap_apply_left j₁ j₂⟩
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · let σ₁ := Equiv.swap i₁ i₂
      have hσ₁j : σ₁ j₁ ≠ i₂ := fun h ↦
        h₁.symm (σ₁.injective (h.trans (Equiv.swap_apply_left i₁ i₂).symm))
      refine ⟨σ₁.trans (Equiv.swap (σ₁ j₁) j₂), ?_, ?_⟩
      · simp only [Equiv.trans_apply, σ₁, Equiv.swap_apply_left]
        rw [Equiv.swap_apply_of_ne_of_ne hσ₁j.symm h₂]
      · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  rcases hex with ⟨σ, hσi, hσj⟩
  have hm : Finsupp.single i₂ 4 + Finsupp.single j₂ 2 =
      (Finsupp.single i₁ 4 + Finsupp.single j₁ 2).mapDomain σ := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single, hσi, hσj]
  rw [hm]
  exact (sum_genHyperoctahedron_permCoord σ (Finsupp.single i₁ 4 + Finsupp.single j₁ 2)).symm

private lemma sum_genHyperoctahedron_X_triple_sq_eq {n k : ℕ}
    {a₁ b₁ c₁ a₂ b₂ c₂ : Fin n} (hab₁ : a₁ ≠ b₁) (hac₁ : a₁ ≠ c₁) (hbc₁ : b₁ ≠ c₁)
    (hab₂ : a₂ ≠ b₂) (hac₂ : a₂ ≠ c₂) (hbc₂ : b₂ ≠ c₂) :
    ∑ x ∈ genHyperoctahedron n k,
        evalVec (monomial
          (Finsupp.single a₁ 2 + Finsupp.single b₁ 2 + Finsupp.single c₁ 2) 1) x =
      ∑ x ∈ genHyperoctahedron n k,
        evalVec (monomial
          (Finsupp.single a₂ 2 + Finsupp.single b₂ 2 + Finsupp.single c₂ 2) 1) x := by
  have hex : ∃ σ : Equiv.Perm (Fin n), σ a₁ = a₂ ∧ σ b₁ = b₂ ∧ σ c₁ = c₂ := by
    let σ₁ := Equiv.swap a₁ a₂
    have hσ₁b : σ₁ b₁ ≠ a₂ := fun h ↦
      hab₁.symm (σ₁.injective (h.trans (Equiv.swap_apply_left a₁ a₂).symm))
    have hσ₁c : σ₁ c₁ ≠ a₂ := fun h ↦
      hac₁.symm (σ₁.injective (h.trans (Equiv.swap_apply_left a₁ a₂).symm))
    let σ₂ := Equiv.swap (σ₁ b₁) b₂
    have hσ₂a : σ₂ a₂ = a₂ := Equiv.swap_apply_of_ne_of_ne hσ₁b.symm hab₂
    have hσ₂c : σ₂ (σ₁ c₁) ≠ a₂ := by
      rw [← hσ₂a]
      exact σ₂.injective.ne hσ₁c
    have hσ₂cb : σ₂ (σ₁ c₁) ≠ b₂ := by
      have hne : σ₁ c₁ ≠ σ₁ b₁ := σ₁.injective.ne hbc₁.symm
      intro h
      exact hne (σ₂.injective (h.trans (Equiv.swap_apply_left (σ₁ b₁) b₂).symm))
    let σ₃ := Equiv.swap (σ₂ (σ₁ c₁)) c₂
    refine ⟨(σ₁.trans σ₂).trans σ₃, ?_, ?_, ?_⟩
    · simp only [Equiv.trans_apply, σ₁, Equiv.swap_apply_left, hσ₂a]
      exact Equiv.swap_apply_of_ne_of_ne hσ₂c.symm hac₂
    · simp only [Equiv.trans_apply, σ₂, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hσ₂cb.symm hbc₂
    · simp only [Equiv.trans_apply, σ₃, Equiv.swap_apply_left]
  rcases hex with ⟨σ, hσa, hσb, hσc⟩
  have hm : Finsupp.single a₂ 2 + Finsupp.single b₂ 2 + Finsupp.single c₂ 2 =
      (Finsupp.single a₁ 2 + Finsupp.single b₁ 2 + Finsupp.single c₁ 2).mapDomain σ := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      hσa, hσb, hσc]
  rw [hm]
  exact (sum_genHyperoctahedron_permCoord σ
    (Finsupp.single a₁ 2 + Finsupp.single b₁ 2 + Finsupp.single c₁ 2)).symm

private lemma polyF63_eq :
    polyF63 =
      2 * (X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6) -
        15 * (X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 2 ^ 2 +
              X 0 ^ 2 * X 2 ^ 4 + X 1 ^ 4 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 4) +
        180 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 := rfl

/-- For $n \ge 3$ and any degree-$6$ harmonic polynomial $f$, the orbit sum of $f$ over
$\mathcal{I}_k^n$ is proportional to that of $f_{6,3}^{g_0}$ with factor
$\frac{1}{6} \sum_i \mathrm{coeff}_{x_i^6}(f)$. -/
theorem sum_genHyperoctahedron_harmonic_six {n k : ℕ} (hn : 3 ≤ n)
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ harmonicSubmodule (Fin n) ℝ 6) :
    let g₀ : StrictMonoEmb n 3 :=
      ⟨![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩], by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def]⟩
    ∑ x ∈ genHyperoctahedron n k, evalVec f x =
      ((∑ i : Fin n, f.coeff (Finsupp.single i 6)) / 6) *
        ∑ x ∈ genHyperoctahedron n k, evalVec (embedMonotone polyF63 g₀) x := by
  intro g₀
  obtain ⟨hhom, hlap⟩ := mem_harmonicSubmodule_iff.mp hf
  have hdeg : ∀ m ∈ f.support, ∑ i : Fin n, m i = 6 := fun m hm ↦ by
    have h := hhom (Finsupp.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  let A₆ : ℝ :=
    ∑ x ∈ genHyperoctahedron n k, evalVec ((X (g₀.1 0) : MvPolynomial (Fin n) ℝ) ^ 6) x
  let B₆ : ℝ :=
    ∑ x ∈ genHyperoctahedron n k,
      evalVec (monomial (Finsupp.single (g₀.1 0) 4 + Finsupp.single (g₀.1 1) 2) 1) x
  let C₆ : ℝ :=
    ∑ x ∈ genHyperoctahedron n k,
      evalVec (monomial
        (Finsupp.single (g₀.1 0) 2 + Finsupp.single (g₀.1 1) 2 + Finsupp.single (g₀.1 2) 2) 1) x
  have h01 : g₀.1 0 ≠ g₀.1 1 := g₀.2.injective.ne (by decide)
  have h02 : g₀.1 0 ≠ g₀.1 2 := g₀.2.injective.ne (by decide)
  have h12 : g₀.1 1 ≠ g₀.1 2 := g₀.2.injective.ne (by decide)
  have hf63 : ∑ x ∈ genHyperoctahedron n k, evalVec (embedMonotone polyF63 g₀) x =
      6 * (A₆ - 15 * B₆ + 30 * C₆) := by
    have heval : ∀ x : EuclideanSpace ℝ (Fin n),
        evalVec (embedMonotone polyF63 g₀) x =
          2 * (evalVec ((X (g₀.1 0) : MvPolynomial (Fin n) ℝ) ^ 6) x +
               evalVec ((X (g₀.1 1) : MvPolynomial (Fin n) ℝ) ^ 6) x +
               evalVec ((X (g₀.1 2) : MvPolynomial (Fin n) ℝ) ^ 6) x) -
          15 * (evalVec (monomial (Finsupp.single (g₀.1 0) 4 + Finsupp.single (g₀.1 1) 2) 1) x +
                evalVec (monomial (Finsupp.single (g₀.1 1) 4 + Finsupp.single (g₀.1 0) 2) 1) x +
                evalVec (monomial (Finsupp.single (g₀.1 0) 4 + Finsupp.single (g₀.1 2) 2) 1) x +
                evalVec (monomial (Finsupp.single (g₀.1 2) 4 + Finsupp.single (g₀.1 0) 2) 1) x +
                evalVec (monomial (Finsupp.single (g₀.1 1) 4 + Finsupp.single (g₀.1 2) 2) 1) x +
                evalVec (monomial (Finsupp.single (g₀.1 2) 4 + Finsupp.single (g₀.1 1) 2) 1) x) +
          180 * evalVec (monomial
            (Finsupp.single (g₀.1 0) 2 + Finsupp.single (g₀.1 1) 2 +
              Finsupp.single (g₀.1 2) 2) 1) x := by
      intro x
      have hlhs : evalVec (embedMonotone polyF63 g₀) x =
          2 * ((x.ofLp (g₀.1 0)) ^ 6 + (x.ofLp (g₀.1 1)) ^ 6 + (x.ofLp (g₀.1 2)) ^ 6) -
          15 * ((x.ofLp (g₀.1 0)) ^ 4 * (x.ofLp (g₀.1 1)) ^ 2 +
                (x.ofLp (g₀.1 1)) ^ 4 * (x.ofLp (g₀.1 0)) ^ 2 +
                (x.ofLp (g₀.1 0)) ^ 4 * (x.ofLp (g₀.1 2)) ^ 2 +
                (x.ofLp (g₀.1 2)) ^ 4 * (x.ofLp (g₀.1 0)) ^ 2 +
                (x.ofLp (g₀.1 1)) ^ 4 * (x.ofLp (g₀.1 2)) ^ 2 +
                (x.ofLp (g₀.1 2)) ^ 4 * (x.ofLp (g₀.1 1)) ^ 2) +
          180 * ((x.ofLp (g₀.1 0)) ^ 2 * (x.ofLp (g₀.1 1)) ^ 2 * (x.ofLp (g₀.1 2)) ^ 2) := by
        simp only [polyF63_eq, evalVec_embedMonotone, map_add, map_sub, map_mul, map_pow,
          map_ofNat, eval_X]
        ring
      rw [hlhs]
      simp only [evalVec_def, eval_pow, eval_X, eval_monomial, one_mul]
      rw [Finsupp.prod_add_index (by simp) (by intros; exact pow_add _ _ _),
        Finsupp.prod_add_index (by simp) (by intros; exact pow_add _ _ _),
        Finsupp.prod_add_index (by simp) (by intros; exact pow_add _ _ _),
        Finsupp.prod_add_index (by simp) (by intros; exact pow_add _ _ _),
        Finsupp.prod_add_index (by simp) (by intros; exact pow_add _ _ _),
        Finsupp.prod_add_index (by simp) (by intros; exact pow_add _ _ _),
        Finsupp.prod_add_index (by simp) (by intros; exact pow_add _ _ _),
        Finsupp.prod_add_index (by simp) (by intros; exact pow_add _ _ _)]
      simp only [prod_single_pow]
    simp only [heval, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_genHyperoctahedron_X_pow_six_eq (k := k) (g₀.1 1) (g₀.1 0),
      sum_genHyperoctahedron_X_pow_six_eq (k := k) (g₀.1 2) (g₀.1 0),
      sum_genHyperoctahedron_X_four_sq_eq (k := k) h01.symm h01,
      sum_genHyperoctahedron_X_four_sq_eq (k := k) h02 h01,
      sum_genHyperoctahedron_X_four_sq_eq (k := k) h02.symm h01,
      sum_genHyperoctahedron_X_four_sq_eq (k := k) h12 h01,
      sum_genHyperoctahedron_X_four_sq_eq (k := k) h12.symm h01]
    change 2 * (A₆ + A₆ + A₆) - 15 * (B₆ + B₆ + B₆ + B₆ + B₆ + B₆) + 180 * C₆ =
      6 * (A₆ - 15 * B₆ + 30 * C₆)
    ring
  have hshape : ∀ m ∈ f.support,
      (∃ i : Fin n, m i % 2 = 1) ∨
      (∃ i : Fin n, m = Finsupp.single i 6) ∨
      (∃ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        m = Finsupp.single p.1 4 + Finsupp.single p.2 2) ∨
      (∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
        m = ∑ i ∈ S, Finsupp.single i 2) := by
    intro m hm
    by_cases hodd : ∃ i : Fin n, m i % 2 = 1
    · exact Or.inl hodd
    · right
      push Not at hodd
      have hev : ∀ i : Fin n, m i % 2 = 0 := fun i ↦ by have := hodd i; omega
      have hm6 := hdeg m hm
      by_cases hsix : ∃ i : Fin n, m i = 6
      · rcases hsix with ⟨i, hi6⟩
        left
        refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; simp [hi6]
        · have hle : m i + m j ≤ 6 := by
            rw [← hm6]
            exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i) (Finset.mem_univ j) (Ne.symm hji)
          simp [hji]; omega
      · right
        push Not at hsix
        by_cases hfour : ∃ i : Fin n, m i = 4
        · rcases hfour with ⟨i, hi4⟩
          left
          have hrem : ∑ j ∈ Finset.univ.erase i, m j = 2 := by
            have := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)
            omega
          have hexj : ∃ j ∈ Finset.univ.erase i, m j ≠ 0 := by
            by_contra h0
            push Not at h0
            simp [Finset.sum_eq_zero h0] at hrem
          rcases hexj with ⟨j, hj_er, _⟩
          have hji : j ≠ i := (Finset.mem_erase.mp hj_er).1
          have hle : m j ≤ 2 := by
            rw [← hrem]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj_er
          have hmj2 : m j = 2 := by have := hev j; omega
          refine ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hji.symm⟩,
            Finsupp.ext fun l ↦ ?_⟩
          simp only [Finsupp.add_apply, Finsupp.single_apply]
          by_cases hli : l = i
          · subst hli; simp [hi4, hji]
          · by_cases hlj : l = j
            · subst hlj; simp [hmj2, hji.symm]
            · have hsum3 : m i + m j + m l ≤ 6 := by
                have hle' : m i + m j ≤ ∑ u ∈ Finset.univ.erase l, m u := by
                  have hpair_sub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.erase l := by
                    intro u hu
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl <;>
                      simp [Finset.mem_erase, Ne.symm hli, Ne.symm hlj]
                  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u : Fin n ↦ m u)
                    hpair_sub (fun _ _ _ ↦ Nat.zero_le _)
                  rwa [Finset.sum_pair hji.symm] at this
                have := Finset.add_sum_erase Finset.univ m (Finset.mem_univ l)
                omega
              simp [Ne.symm hli, Ne.symm hlj]; omega
        · right
          push Not at hfour
          have hle2 : ∀ i : Fin n, m i ≤ 2 := fun i ↦ by
            have hle : m i ≤ 6 := by
              rw [← hm6]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            have := hev i; have := hfour i; have := hsix i; omega
          let S := Finset.univ.filter fun i : Fin n ↦ m i ≠ 0
          have hmi2 : ∀ i ∈ S, m i = 2 := fun i hi ↦ by
            have hne : m i ≠ 0 := (Finset.mem_filter.mp hi).2
            have := hev i; have := hle2 i; omega
          have hsumS : ∑ i ∈ S, m i = 6 := by
            rw [← hm6]
            exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
              exact hi
          have hScard : S.card = 3 := by
            have h1 : ∑ i ∈ S, m i = S.card * 2 := by
              rw [Finset.sum_congr rfl hmi2, Finset.sum_const, smul_eq_mul]
            omega
          refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩,
            Finsupp.ext fun j ↦ ?_⟩
          rw [Finset.sum_apply']
          by_cases hjS : j ∈ S
          · rw [hmi2 j hjS, Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [hij]
            · intro hnot; exact False.elim (hnot hjS)
          · have hmj0 : m j = 0 := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjS
              exact hjS
            rw [hmj0]
            symm
            refine Finset.sum_eq_zero fun i hiS ↦ ?_
            have hij : j ≠ i := fun h ↦ hjS (h ▸ hiS)
            simp [hij]
  let coeffA : ℝ := ∑ i : Fin n, f.coeff (Finsupp.single i 6)
  let coeffB : ℝ := ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
    f.coeff (Finsupp.single p.1 4 + Finsupp.single p.2 2)
  let coeffC : ℝ := ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
    f.coeff (∑ i ∈ S, Finsupp.single i 2)
  have hsum_f : ∑ x ∈ genHyperoctahedron n k, evalVec f x =
      A₆ * coeffA + B₆ * coeffB + C₆ * coeffC := by
    conv_lhs => rw [f.as_sum]
    simp only [evalVec_def, map_sum, Finset.sum_comm (s := genHyperoctahedron n k)]
    have hsplit : ∀ m ∈ f.support,
        (∑ x ∈ genHyperoctahedron n k, eval (fun j ↦ x j) (monomial m (f.coeff m))) =
          (∑ i : Fin n, if m = Finsupp.single i 6 then A₆ * f.coeff m else 0) +
          (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
            if m = Finsupp.single p.1 4 + Finsupp.single p.2 2 then B₆ * f.coeff m else 0) +
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
            if m = ∑ i ∈ S, Finsupp.single i 2 then C₆ * f.coeff m else 0) := by
      intro m hm
      rcases hshape m hm with ⟨i, hi⟩ | ⟨i, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨S, hS, rfl⟩
      · have h0 := sum_genHyperoctahedron_monomial_of_odd (k := k) i (f.coeff m) hi
        simp only [evalVec_def] at h0
        have hs1 : (∑ j : Fin n, if m = Finsupp.single j 6 then A₆ * f.coeff m else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hmj
          · subst hmj; by_cases hij : i = j <;> simp [hij] at hi
          · rfl
        have hs2 : (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
            if m = Finsupp.single p.1 4 + Finsupp.single p.2 2 then B₆ * f.coeff m else 0) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          split_ifs with hmp
          · subst hmp
            have hpne := (Finset.mem_offDiag.mp hp).2.2
            by_cases hi1 : i = p.1 <;> by_cases hi2 : i = p.2 <;> simp [hi1, hi2, hpne] at hi
          · rfl
        have hs3 : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
            if m = ∑ l ∈ S, Finsupp.single l 2 then C₆ * f.coeff m else 0) = 0 := by
          refine Finset.sum_eq_zero fun S _ ↦ ?_
          split_ifs with hmS
          · subst hmS
            have hev_i : (∑ l ∈ S, Finsupp.single l 2) i % 2 = 0 := by
              rw [Finset.sum_apply', Finset.sum_nat_mod]
              have hterm : ∀ l ∈ S, (Finsupp.single l 2) i % 2 = 0 := fun l _ ↦ by
                by_cases hli : l = i <;> simp [hli]
              rw [Finset.sum_congr rfl hterm]
              simp
            omega
          · rfl
        rw [h0, hs1, hs2, hs3, add_zero, add_zero]
      · have hmon : monomial (Finsupp.single i 6) (f.coeff (Finsupp.single i 6)) =
            C (f.coeff (Finsupp.single i 6)) * (X i : MvPolynomial (Fin n) ℝ) ^ 6 := by
          rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
        have hval : (∑ x ∈ genHyperoctahedron n k,
            eval (fun j ↦ x j) (monomial (Finsupp.single i 6) (f.coeff (Finsupp.single i 6)))) =
            A₆ * f.coeff (Finsupp.single i 6) := by
          rw [hmon]
          simp only [eval_mul, eval_C, ← Finset.mul_sum]
          have hswap := sum_genHyperoctahedron_X_pow_six_eq (k := k) i (g₀.1 0)
          dsimp only [A₆]
          simp only [evalVec_def] at hswap ⊢
          rw [hswap, mul_comm]
        rw [hval]
        have h1 : (∑ j : Fin n,
            if Finsupp.single i 6 = Finsupp.single j 6 then
              A₆ * f.coeff (Finsupp.single i 6) else 0) =
            A₆ * f.coeff (Finsupp.single i 6) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            have hne : Finsupp.single i 6 ≠ Finsupp.single j 6 := fun h ↦
              hji ((Finsupp.single_left_inj (by decide : (6 : ℕ) ≠ 0)).mp h.symm)
            simp [hne]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
        have h2 : (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
            if Finsupp.single i 6 = Finsupp.single p.1 4 + Finsupp.single p.2 2 then
              B₆ * f.coeff (Finsupp.single i 6) else 0) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          split_ifs with heq
          · have hpne := (Finset.mem_offDiag.mp hp).2.2
            have hi_lhs : (Finsupp.single i 6) i = 6 := Finsupp.single_eq_same
            have hi_rhs : (Finsupp.single p.1 4 + Finsupp.single p.2 2 : Fin n →₀ ℕ) i ≤ 4 := by
              rw [Finsupp.add_apply]
              by_cases hi1 : i = p.1 <;> by_cases hi2 : i = p.2 <;> simp [hi1, hi2, hpne]
            have hii := DFunLike.congr_fun heq i
            omega
          · rfl
        have h3 : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
            if Finsupp.single i 6 = ∑ l ∈ S, Finsupp.single l 2 then
              C₆ * f.coeff (Finsupp.single i 6) else 0) = 0 := by
          refine Finset.sum_eq_zero fun S _ ↦ ?_
          split_ifs with heq
          · have hi_lhs : (Finsupp.single i 6) i = 6 := Finsupp.single_eq_same
            let fS : Fin n →₀ ℕ := ∑ l ∈ S, Finsupp.single l 2
            have hi_rhs : fS i ≤ 2 := by
              dsimp only [fS]
              rw [Finset.sum_apply']
              by_cases hiS : i ∈ S
              · rw [Finset.sum_eq_single i]
                · simp
                · intro l _ hli; simp [hli]
                · intro hnot; exact False.elim (hnot hiS)
              · have : ∑ l ∈ S, (Finsupp.single l 2) i = 0 :=
                  Finset.sum_eq_zero fun l hl ↦ by
                    simp [show i ≠ l from fun h ↦ hiS (h ▸ hl)]
                omega
            have hii := DFunLike.congr_fun heq i
            change (Finsupp.single i 6) i = fS i at hii
            omega
          · rfl
        rw [h1, h2, h3, add_zero, add_zero]
      · have hpne := (Finset.mem_offDiag.mp hp).2.2
        have hmon : monomial (Finsupp.single p.1 4 + Finsupp.single p.2 2)
            (f.coeff (Finsupp.single p.1 4 + Finsupp.single p.2 2)) =
            C (f.coeff (Finsupp.single p.1 4 + Finsupp.single p.2 2)) *
              monomial (Finsupp.single p.1 4 + Finsupp.single p.2 2) 1 := by
          rw [C_mul_monomial, mul_one]
        have hval : (∑ x ∈ genHyperoctahedron n k,
            eval (fun j ↦ x j) (monomial (Finsupp.single p.1 4 + Finsupp.single p.2 2)
              (f.coeff (Finsupp.single p.1 4 + Finsupp.single p.2 2)))) =
            B₆ * f.coeff (Finsupp.single p.1 4 + Finsupp.single p.2 2) := by
          rw [hmon]
          simp only [eval_mul, eval_C, ← Finset.mul_sum]
          have hswap := sum_genHyperoctahedron_X_four_sq_eq (k := k) hpne h01
          dsimp only [B₆]
          simp only [evalVec_def] at hswap ⊢
          rw [hswap, mul_comm]
        rw [hval]
        have h1 : (∑ j : Fin n,
            if Finsupp.single p.1 4 + Finsupp.single p.2 2 = Finsupp.single j 6 then
              A₆ * f.coeff (Finsupp.single p.1 4 + Finsupp.single p.2 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with heq
          · have hj_rhs : (Finsupp.single j 6) j = 6 := Finsupp.single_eq_same
            have hj_lhs : (Finsupp.single p.1 4 + Finsupp.single p.2 2 : Fin n →₀ ℕ) j ≤ 4 := by
              rw [Finsupp.add_apply]
              by_cases hj1 : j = p.1 <;> by_cases hj2 : j = p.2 <;> simp [hj1, hj2, hpne]
            have hjj := DFunLike.congr_fun heq j
            omega
          · rfl
        have h2 : (∑ q ∈ (Finset.univ : Finset (Fin n)).offDiag,
            if Finsupp.single p.1 4 + Finsupp.single p.2 2 =
                Finsupp.single q.1 4 + Finsupp.single q.2 2 then
              B₆ * f.coeff (Finsupp.single p.1 4 + Finsupp.single p.2 2) else 0) =
            B₆ * f.coeff (Finsupp.single p.1 4 + Finsupp.single p.2 2) := by
          rw [Finset.sum_eq_single p]
          · simp
          · intro q hq hqne
            have hqne' := (Finset.mem_offDiag.mp hq).2.2
            split_ifs with heq
            · exfalso
              apply hqne
              refine Prod.ext ?_ ?_
              · have hp1 := DFunLike.congr_fun heq p.1
                simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne hpne, add_zero, Finsupp.single_apply] at hp1
                by_cases h11 : p.1 = q.1
                · exact h11.symm
                · by_cases h12' : p.1 = q.2
                  · rw [h12'] at hp1; simp [hqne'] at hp1
                  · simp [Ne.symm h11, Ne.symm h12'] at hp1
              · have hp2 := DFunLike.congr_fun heq p.2
                simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hpne.symm,
                  Finsupp.single_eq_same, zero_add, Finsupp.single_apply] at hp2
                by_cases h22 : p.2 = q.2
                · exact h22.symm
                · by_cases h21 : p.2 = q.1
                  · rw [h21] at hp2; simp [hqne'.symm] at hp2
                  · simp [Ne.symm h21, Ne.symm h22] at hp2
            · rfl
          · intro hnot; exact False.elim (hnot hp)
        have h3 : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
            if Finsupp.single p.1 4 + Finsupp.single p.2 2 = ∑ l ∈ S, Finsupp.single l 2 then
              C₆ * f.coeff (Finsupp.single p.1 4 + Finsupp.single p.2 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun S _ ↦ ?_
          split_ifs with heq
          · have hp1_lhs : (Finsupp.single p.1 4 + Finsupp.single p.2 2 : Fin n →₀ ℕ) p.1 = 4 := by
              simp [hpne]
            let fS : Fin n →₀ ℕ := ∑ l ∈ S, Finsupp.single l 2
            have hp1_rhs : fS p.1 ≤ 2 := by
              dsimp only [fS]
              rw [Finset.sum_apply']
              by_cases hp1S : p.1 ∈ S
              · rw [Finset.sum_eq_single p.1]
                · simp
                · intro l _ hlp; simp [hlp]
                · intro hnot; exact False.elim (hnot hp1S)
              · have : ∑ l ∈ S, (Finsupp.single l 2) p.1 = 0 :=
                  Finset.sum_eq_zero fun l hl ↦ by
                    simp [show p.1 ≠ l from fun h ↦ hp1S (h ▸ hl)]
                omega
            have hp1_eq := DFunLike.congr_fun heq p.1
            change (Finsupp.single p.1 4 + Finsupp.single p.2 2 : Fin n →₀ ℕ) p.1 = fS p.1 at hp1_eq
            omega
          · rfl
        rw [h1, h2, h3, zero_add, add_zero]
      · obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hS
        rcases Finset.card_eq_three.mp hScard with ⟨a, b, c, hab, hac, hbc, rfl⟩
        have htriple : ∑ l ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single l 2 =
            Finsupp.single a 2 + Finsupp.single b 2 + Finsupp.single c 2 := by
          rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
        have hmon : monomial (Finsupp.single a 2 + Finsupp.single b 2 + Finsupp.single c 2)
            (f.coeff (Finsupp.single a 2 + Finsupp.single b 2 + Finsupp.single c 2)) =
            C (f.coeff (Finsupp.single a 2 + Finsupp.single b 2 + Finsupp.single c 2)) *
              monomial (Finsupp.single a 2 + Finsupp.single b 2 + Finsupp.single c 2) 1 := by
          rw [C_mul_monomial, mul_one]
        have hval : (∑ x ∈ genHyperoctahedron n k,
            eval (fun j ↦ x j) (monomial (∑ l ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single l 2)
              (f.coeff (∑ l ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single l 2)))) =
            C₆ * f.coeff (∑ l ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single l 2) := by
          rw [htriple, hmon]
          simp only [eval_mul, eval_C, ← Finset.mul_sum]
          have hswap := sum_genHyperoctahedron_X_triple_sq_eq (k := k) hab hac hbc h01 h02 h12
          dsimp only [C₆]
          simp only [evalVec_def] at hswap ⊢
          rw [hswap, mul_comm]
        rw [hval]
        have h1 : (∑ j : Fin n,
            if (∑ l ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single l 2) = Finsupp.single j 6 then
              A₆ * f.coeff (∑ l ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single l 2)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with heq
          · have hj_rhs : (Finsupp.single j 6) j = 6 := Finsupp.single_eq_same
            let fABC : Fin n →₀ ℕ := ∑ l ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single l 2
            have hj_lhs : fABC j ≤ 2 := by
              dsimp only [fABC]
              rw [htriple, Finsupp.add_apply, Finsupp.add_apply]
              by_cases hja : j = a <;> by_cases hjb : j = b <;> by_cases hjc : j = c <;>
                simp [hja, hjb, hjc, hab, hac, hbc]
            have hj_eq := DFunLike.congr_fun heq j
            change fABC j = (Finsupp.single j 6) j at hj_eq
            omega
          · rfl
        have h2 : (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
            if (∑ l ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single l 2) =
                Finsupp.single p.1 4 + Finsupp.single p.2 2 then
              B₆ * f.coeff (∑ l ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single l 2)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          split_ifs with heq
          · have hpne := (Finset.mem_offDiag.mp hp).2.2
            have hp1_rhs : (Finsupp.single p.1 4 + Finsupp.single p.2 2 : Fin n →₀ ℕ) p.1 = 4 := by
              simp [hpne]
            let fABC : Fin n →₀ ℕ := ∑ l ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single l 2
            have hp1_lhs : fABC p.1 ≤ 2 := by
              dsimp only [fABC]
              rw [htriple, Finsupp.add_apply, Finsupp.add_apply]
              by_cases hja : p.1 = a <;> by_cases hjb : p.1 = b <;> by_cases hjc : p.1 = c <;>
                simp [hja, hjb, hjc, hab, hac, hbc]
            have hp1_eq := DFunLike.congr_fun heq p.1
            change fABC p.1 =
              (Finsupp.single p.1 4 + Finsupp.single p.2 2 : Fin n →₀ ℕ) p.1 at hp1_eq
            omega
          · rfl
        have h3 : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
            if (∑ l ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single l 2) =
                ∑ l ∈ S, Finsupp.single l 2 then
              C₆ * f.coeff (∑ l ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single l 2) else 0) =
            C₆ * f.coeff (∑ l ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single l 2) := by
          rw [Finset.sum_eq_single ({a, b, c} : Finset (Fin n))]
          · simp
          · intro S _ hSne
            split_ifs with heq
            · exfalso
              apply hSne
              ext j
              have hj := DFunLike.congr_fun heq j
              rw [htriple, Finset.sum_apply', Finsupp.add_apply, Finsupp.add_apply] at hj
              refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
              · rw [Finset.sum_eq_single j] at hj
                · simp only [Finsupp.single_eq_same] at hj
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  by_cases hja : j = a
                  · exact Or.inl hja
                  · by_cases hjb : j = b
                    · exact Or.inr (Or.inl hjb)
                    · by_cases hjc : j = c
                      · exact Or.inr (Or.inr hjc)
                      · simp [hja, hjb, hjc] at hj
                · intro l _ hlj; simp [hlj]
                · intro hnot; exact False.elim (hnot h)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at h
                have hval2 : (∑ l ∈ S, (Finsupp.single l 2) j) = 2 := by
                  rcases h with rfl | rfl | rfl <;>
                    simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm] at hj ⊢ <;> omega
                by_contra hnot
                have : ∑ l ∈ S, (Finsupp.single l 2) j = 0 :=
                  Finset.sum_eq_zero fun l hl ↦ by
                    simp [show j ≠ l from fun h ↦ hnot (h ▸ hl)]
                omega
            · rfl
          · intro hnot; exact False.elim (hnot hS)
        rw [h1, h2, h3, zero_add, zero_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hA_part : (∑ m ∈ f.support, ∑ i : Fin n,
        if m = Finsupp.single i 6 then A₆ * f.coeff m else 0) = A₆ * coeffA := by
      rw [Finset.sum_comm]
      simp only [coeffA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : Finsupp.single i 6 ∈ f.support
      · rw [Finset.sum_eq_single (Finsupp.single i 6)]
        · simp
        · intro m _ hne; simp [hne]
        · intro hnot; exact False.elim (hnot hi)
      · have hc0 : f.coeff (Finsupp.single i 6) = 0 := Finsupp.notMem_support_iff.mp hi
        rw [hc0, mul_zero]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hne : m ≠ Finsupp.single i 6 := fun h ↦ hi (h ▸ hm)
        simp [hne]
    have hB_part : (∑ m ∈ f.support, ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        if m = Finsupp.single p.1 4 + Finsupp.single p.2 2 then B₆ * f.coeff m else 0) =
        B₆ * coeffB := by
      rw [Finset.sum_comm]
      simp only [coeffB, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : Finsupp.single p.1 4 + Finsupp.single p.2 2 ∈ f.support
      · rw [Finset.sum_eq_single (Finsupp.single p.1 4 + Finsupp.single p.2 2)]
        · simp
        · intro m _ hne; simp [hne]
        · intro hnot; exact False.elim (hnot hp)
      · have hc0 : f.coeff (Finsupp.single p.1 4 + Finsupp.single p.2 2) = 0 :=
          Finsupp.notMem_support_iff.mp hp
        rw [hc0, mul_zero]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        simp [show m ≠ Finsupp.single p.1 4 + Finsupp.single p.2 2 from fun h ↦ hp (h ▸ hm)]
    have hC_part : (∑ m ∈ f.support, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
        if m = ∑ i ∈ S, Finsupp.single i 2 then C₆ * f.coeff m else 0) = C₆ * coeffC := by
      rw [Finset.sum_comm]
      simp only [coeffC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hS : (∑ i ∈ S, Finsupp.single i 2) ∈ f.support
      · rw [Finset.sum_eq_single (∑ i ∈ S, Finsupp.single i 2)]
        · simp
        · intro m _ hne; simp [hne]
        · intro hnot; exact False.elim (hnot hS)
      · have hc0 : f.coeff (∑ i ∈ S, Finsupp.single i 2) = 0 := Finsupp.notMem_support_iff.mp hS
        rw [hc0, mul_zero]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        simp [show m ≠ ∑ i ∈ S, Finsupp.single i 2 from fun h ↦ hS (h ▸ hm)]
    rw [hA_part, hB_part, hC_part]
  have hrel1 : 30 * coeffA + 2 * coeffB = 0 := by
    have hlap_i : ∀ i : Fin n,
        30 * f.coeff (Finsupp.single i 6) +
          2 * ∑ j ∈ Finset.univ.erase i,
            f.coeff (Finsupp.single i 4 + Finsupp.single j 2) = 0 := by
      intro i
      have h0 : (laplacian f).coeff (Finsupp.single i 4) = 0 := by simp [hlap]
      rw [laplacian_apply, coeff_sum] at h0
      simp_rw [coeff_pderiv_pderiv] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
      have hdiag : f.coeff (Finsupp.single i 4 + Finsupp.single i 2) *
          ((((Finsupp.single i 4) i + 2 : ℕ) : ℝ) * (((Finsupp.single i 4) i + 1 : ℕ) : ℝ)) =
          30 * f.coeff (Finsupp.single i 6) := by
        have hadd : Finsupp.single i 4 + Finsupp.single i 2 = Finsupp.single i 6 := by
          ext j; by_cases hji : j = i <;> simp [hji]
        rw [hadd, Finsupp.single_eq_same]
        norm_num
        ring
      have hoff : (∑ l ∈ Finset.univ.erase i,
          f.coeff (Finsupp.single i 4 + Finsupp.single l 2) *
            ((((Finsupp.single i 4) l + 2 : ℕ) : ℝ) *
              (((Finsupp.single i 4) l + 1 : ℕ) : ℝ))) =
          2 * ∑ j ∈ Finset.univ.erase i,
            f.coeff (Finsupp.single i 4 + Finsupp.single j 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hli : l ≠ i := (Finset.mem_erase.mp hl).1
        rw [Finsupp.single_eq_of_ne hli]
        norm_num
        ring
      rw [hdiag, hoff] at h0
      exact h0
    have hsum_i : (∑ i : Fin n,
        (30 * f.coeff (Finsupp.single i 6) +
          2 * ∑ j ∈ Finset.univ.erase i,
            f.coeff (Finsupp.single i 4 + Finsupp.single j 2))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hlap_i i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_i
    have hB_eq : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        f.coeff (Finsupp.single i 4 + Finsupp.single j 2)) = coeffB := by
      dsimp only [coeffB]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ (p.1, p.2))
        (fun p hp ↦ Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ p.1, Finset.mem_univ p.2,
            (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1.symm⟩)
        (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
        (fun q hq ↦ ⟨⟨q.1, q.2⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr
            ⟨(Finset.mem_offDiag.mp hq).2.2.symm, Finset.mem_univ q.2⟩⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hB_eq] at hsum_i
    exact hsum_i
  have hrel2 : 24 * coeffB + 12 * coeffC = 0 := by
    have hlap_p : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        12 * f.coeff (Finsupp.single p.1 4 + Finsupp.single p.2 2) +
        12 * f.coeff (Finsupp.single p.2 4 + Finsupp.single p.1 2) +
        2 * ∑ l ∈ (Finset.univ.erase p.1).erase p.2,
          f.coeff (Finsupp.single p.1 2 + Finsupp.single p.2 2 + Finsupp.single l 2) = 0 := by
      intro p hp
      have hpne := (Finset.mem_offDiag.mp hp).2.2
      let base := Finsupp.single p.1 2 + Finsupp.single p.2 2
      have h0 : (laplacian f).coeff base = 0 := by simp [hlap]
      rw [laplacian_apply, coeff_sum] at h0
      simp_rw [coeff_pderiv_pderiv] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpne.symm, Finset.mem_univ p.2⟩)] at h0
      have ht1 : f.coeff (base + Finsupp.single p.1 2) *
          (((base p.1 + 2 : ℕ) : ℝ) * ((base p.1 + 1 : ℕ) : ℝ)) =
          12 * f.coeff (Finsupp.single p.1 4 + Finsupp.single p.2 2) := by
        have hadd : base + Finsupp.single p.1 2 = Finsupp.single p.1 4 + Finsupp.single p.2 2 := by
          ext j; simp only [base, Finsupp.add_apply, Finsupp.single_apply]
          by_cases hj1 : p.1 = j <;> by_cases hj2 : p.2 = j <;> simp_all
        have hb1 : base p.1 = 2 := by
          dsimp only [base]
          rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpne]
          ring
        rw [hadd, hb1]
        norm_num
        ring
      have ht2 : f.coeff (base + Finsupp.single p.2 2) *
          (((base p.2 + 2 : ℕ) : ℝ) * ((base p.2 + 1 : ℕ) : ℝ)) =
          12 * f.coeff (Finsupp.single p.2 4 + Finsupp.single p.1 2) := by
        have hadd : base + Finsupp.single p.2 2 = Finsupp.single p.2 4 + Finsupp.single p.1 2 := by
          ext j; simp only [base, Finsupp.add_apply, Finsupp.single_apply]
          by_cases hj1 : p.1 = j <;> by_cases hj2 : p.2 = j <;> simp_all
        have hb2 : base p.2 = 2 := by
          dsimp only [base]
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hpne.symm, Finsupp.single_eq_same]
        rw [hadd, hb2]
        norm_num
        ring
      have ht3 : (∑ l ∈ (Finset.univ.erase p.1).erase p.2,
          f.coeff (base + Finsupp.single l 2) *
            (((base l + 2 : ℕ) : ℝ) * ((base l + 1 : ℕ) : ℝ))) =
          2 * ∑ l ∈ (Finset.univ.erase p.1).erase p.2,
            f.coeff (Finsupp.single p.1 2 + Finsupp.single p.2 2 + Finsupp.single l 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlp2 : l ≠ p.2 := (Finset.mem_erase.mp hl).1
        have hlp1 : l ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hbl : base l = 0 := by simp [base, hlp1, hlp2]
        rw [hbl]
        norm_num
        ring
      rw [ht1, ht2, ht3] at h0
      linarith
    have hsum_p := Finset.sum_eq_zero hlap_p
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at hsum_p
    have hB_swap : (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        f.coeff (Finsupp.single p.2 4 + Finsupp.single p.1 2)) = coeffB := by
      dsimp only [coeffB]
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ p.2, Finset.mem_univ p.1, (Finset.mem_offDiag.mp hp).2.2.symm⟩)
        (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
        (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_offDiag.mpr
          ⟨Finset.mem_univ q.2, Finset.mem_univ q.1, (Finset.mem_offDiag.mp hq).2.2.symm⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hsixfold : (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        ∑ l ∈ (Finset.univ.erase p.1).erase p.2,
          f.coeff (Finsupp.single p.1 2 + Finsupp.single p.2 2 + Finsupp.single l 2)) =
        6 * coeffC := by
      have hfib : (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          ∑ l ∈ (Finset.univ.erase p.1).erase p.2,
            f.coeff (Finsupp.single p.1 2 + Finsupp.single p.2 2 + Finsupp.single l 2)) =
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
            ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
              ∑ l ∈ (Finset.univ.erase p.1).erase p.2,
                if ({p.1, p.2, l} : Finset (Fin n)) = S then
                  f.coeff (Finsupp.single p.1 2 + Finsupp.single p.2 2 + Finsupp.single l 2)
                else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpne := (Finset.mem_offDiag.mp hp).2.2
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlp2 : l ≠ p.2 := (Finset.mem_erase.mp hl).1
        have hlp1 : l ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hcard3 : ({p.1, p.2, l} : Finset (Fin n)).card = 3 := by
          simp [Finset.card_insert_of_notMem, hpne, hlp1.symm, hlp2.symm]
        have hmem : ({p.1, p.2, l} : Finset (Fin n)) ∈
            (Finset.univ : Finset (Fin n)).powersetCard 3 :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩
        rw [Finset.sum_eq_single ({p.1, p.2, l} : Finset (Fin n))]
        · simp
        · intro S _ hne; simp [Ne.symm hne]
        · intro hnot; exact False.elim (hnot hmem)
      rw [hfib]
      dsimp only [coeffC]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rcases Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hS).2 with
        ⟨a, b, c, hab, hac, hbc, rfl⟩
      have htriple : ∑ i ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single i 2 =
          Finsupp.single a 2 + Finsupp.single b 2 + Finsupp.single c 2 := by
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
      rw [htriple]
      let target := Finsupp.single a 2 + Finsupp.single b 2 + Finsupp.single c 2
      have hconst : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          ∀ l ∈ (Finset.univ.erase p.1).erase p.2,
            (if ({p.1, p.2, l} : Finset (Fin n)) = {a, b, c} then
              f.coeff (Finsupp.single p.1 2 + Finsupp.single p.2 2 + Finsupp.single l 2) else 0) =
            if p.1 ∈ ({a, b, c} : Finset (Fin n)) ∧ p.2 ∈ ({a, b, c} : Finset (Fin n)) ∧
              l ∈ ({a, b, c} : Finset (Fin n)) then f.coeff target else 0 := by
        intro p hp l hl
        have hpne := (Finset.mem_offDiag.mp hp).2.2
        have hlp2 : l ≠ p.2 := (Finset.mem_erase.mp hl).1
        have hlp1 : l ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have hset_iff : ({p.1, p.2, l} : Finset (Fin n)) = {a, b, c} ↔
            p.1 ∈ ({a, b, c} : Finset (Fin n)) ∧ p.2 ∈ ({a, b, c} : Finset (Fin n)) ∧
              l ∈ ({a, b, c} : Finset (Fin n)) := by
          refine ⟨fun heq ↦ ⟨heq ▸ by simp, heq ▸ by simp, heq ▸ by simp⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · simp [Finset.card_insert_of_notMem, hab, hac, hbc, hpne, hlp1.symm, hlp2.symm]
        by_cases hcond : p.1 ∈ ({a, b, c} : Finset (Fin n)) ∧ p.2 ∈ ({a, b, c} : Finset (Fin n)) ∧
            l ∈ ({a, b, c} : Finset (Fin n))
        · have heq := hset_iff.mpr hcond
          simp only [heq, hcond, and_self, ↓reduceIte]
          congr 1
          have hsum_eq : ∑ i ∈ ({p.1, p.2, l} : Finset (Fin n)), Finsupp.single i 2 =
              ∑ i ∈ ({a, b, c} : Finset (Fin n)), Finsupp.single i 2 := by rw [heq]
          rw [Finset.sum_insert (by simp [hpne, hlp1.symm]), Finset.sum_pair hlp2.symm, ← add_assoc,
            htriple] at hsum_eq
          exact hsum_eq
        · have hne : ({p.1, p.2, l} : Finset (Fin n)) ≠ {a, b, c} := fun h ↦ hcond (hset_iff.mp h)
          simp only [hne, hcond, ↓reduceIte]
      have h6 : (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          ∑ l ∈ (Finset.univ.erase p.1).erase p.2,
            if p.1 ∈ ({a, b, c} : Finset (Fin n)) ∧ p.2 ∈ ({a, b, c} : Finset (Fin n)) ∧
              l ∈ ({a, b, c} : Finset (Fin n)) then f.coeff target else 0) =
          6 * f.coeff target := by
        have hdom : (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
            ∑ l ∈ (Finset.univ.erase p.1).erase p.2,
              if p.1 ∈ ({a, b, c} : Finset (Fin n)) ∧ p.2 ∈ ({a, b, c} : Finset (Fin n)) ∧
                l ∈ ({a, b, c} : Finset (Fin n)) then f.coeff target else 0) =
            ∑ p ∈ ({a, b, c} : Finset (Fin n)).offDiag,
              ∑ l ∈ (({a, b, c} : Finset (Fin n)).erase p.1).erase p.2, f.coeff target := by
          rw [← Finset.sum_subset (Finset.offDiag_mono (Finset.subset_univ _))]
          · refine Finset.sum_congr rfl fun p hp ↦ ?_
            obtain ⟨hp1, hp2, _⟩ := Finset.mem_offDiag.mp hp
            have hsub : (({a, b, c} : Finset (Fin n)).erase p.1).erase p.2 ⊆
                (Finset.univ.erase p.1).erase p.2 :=
              Finset.erase_subset_erase _ (Finset.erase_subset_erase _ (Finset.subset_univ _))
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun l hl ↦ ?_
              have hlS : l ∈ ({a, b, c} : Finset (Fin n)) :=
                Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)
              simp [hp1, hp2, hlS]
            · intro l hl hnot
              have hlS : l ∉ ({a, b, c} : Finset (Fin n)) := by
                intro hin
                apply hnot
                exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1,
                  Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1, hin⟩⟩
              simp [hlS]
          · intro p hp hnot
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            split_ifs with hcond
            · exfalso
              apply hnot
              exact Finset.mem_offDiag.mpr ⟨hcond.1, hcond.2.1, (Finset.mem_offDiag.mp hp).2.2⟩
            · rfl
        rw [hdom]
        have hcard_off : ({a, b, c} : Finset (Fin n)).offDiag.card = 6 := by
          rw [Finset.offDiag_card]
          have hc : ({a, b, c} : Finset (Fin n)).card = 3 := by
            simp [Finset.card_insert_of_notMem, hab, hac, hbc]
          rw [hc]
        have hinner : ∀ p ∈ ({a, b, c} : Finset (Fin n)).offDiag,
            (∑ l ∈ (({a, b, c} : Finset (Fin n)).erase p.1).erase p.2, f.coeff target) =
              f.coeff target := by
          intro p hp
          obtain ⟨hp1, hp2, hpne⟩ := Finset.mem_offDiag.mp hp
          have hc1 : (({a, b, c} : Finset (Fin n)).erase p.1).card = 2 := by
            rw [Finset.card_erase_of_mem hp1]
            have hc : ({a, b, c} : Finset (Fin n)).card = 3 := by
              simp [Finset.card_insert_of_notMem, hab, hac, hbc]
            omega
          have hc2 : ((({a, b, c} : Finset (Fin n)).erase p.1).erase p.2).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpne.symm, hp2⟩)]
            omega
          rw [Finset.sum_const, hc2, one_nsmul]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, hcard_off, nsmul_eq_mul]
        push_cast
        ring
      have hcongr : (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          ∑ l ∈ (Finset.univ.erase p.1).erase p.2,
            if ({p.1, p.2, l} : Finset (Fin n)) = {a, b, c} then
              f.coeff (Finsupp.single p.1 2 + Finsupp.single p.2 2 + Finsupp.single l 2) else 0) =
          6 * f.coeff target := by
        rw [← h6]
        refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun l hl ↦ hconst p hp l hl
      exact hcongr
    rw [hB_swap, hsixfold] at hsum_p
    change 12 * coeffB + 12 * coeffB + 2 * (6 * coeffC) = 0 at hsum_p
    linarith
  rw [hsum_f, hf63]
  linear_combination (B₆ / 2 - C₆) * hrel1 + (C₆ / 12) * hrel2

end Papers.arxiv_2406_04023
