module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04014.GeneralIdentities
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Sharpness Counterexample and Non-Vacuity Witnesses for the General Framework

Concrete domain instantiations validating the hypotheses of the ranked-poset operator framework in
Florian Schreier-Aigner, *Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 4, `\label{sec:vier}`), under
standard Lean axioms.

## Main declarations

- `skew_cauchy_zero_vars_counterexample`: sharpness witness on `Bool` over `ℚ` showing that the
  skew Cauchy identity for `n = 0` or `m = 0` does not imply `D_y U_x = f(x, y) U_x D_y`.
- `gaussianMoment`: standard Gaussian moments `𝔼[Z^n]`.
- `nat_chain_littlewood_witness`: joint non-vacuity witness on `P = ℕ` (`rk = id`) over `ℚ` with
  `f(x, y) = e^{x y}`, `g(x) = e^{x^2 / 2}`, and `φ [m] = gaussianMoment m`.
-/

public section

namespace Papers.arxiv_2404_04014

/-! ### Zero-variable sharpness counterexample on `Bool` and `ℕ`-chain witness -/

section CounterexampleAndWitness

/-- On `P = Bool` (`false < true`, `rk = Bool.toNat`) over `ℚ` with unit order weights
`ψ = ψPerp = 1_{≥}` and `f = 0`, the skew Cauchy identity holds for all `lam, rho : Bool` at
`n = 0` (any `m`) and `m = 0` (any `n`), whereas `D_y U_x ≠ f(x, y) U_x D_y`. -/
theorem skew_cauchy_zero_vars_counterexample :
    let rk : Bool → ℕ := Bool.toNat
    let ψ : Bool → Bool → ℚ := fun ν lam ↦ if lam ≤ ν then 1 else 0
    let ψPerp : Bool → Bool → ℚ := fun lam μ ↦ if μ ≤ lam then 1 else 0
    let f : MvPowerSeries (Fin 2) ℚ := 0
    ∃ (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp),
      (∀ (m : ℕ) (lam rho : Bool),
        seriesFinsum (fun ν : Bool ↦
          MvPowerSeries.rename (Sum.inl : Fin 0 → Fin 0 ⊕ Fin m)
              (posetSkewSeries rk ψ hψ 0 ν rho) *
            MvPowerSeries.rename (Sum.inr : Fin m → Fin 0 ⊕ Fin m)
              (posetDualSkewSeries rk ψPerp hψPerp m ν lam)) =
          (∏ i : Fin 0, ∏ j : Fin m, MvPowerSeries.substPair f (Sum.inl i) (Sum.inr j)) *
            seriesFinsum (fun μ : Bool ↦
              MvPowerSeries.rename (Sum.inl : Fin 0 → Fin 0 ⊕ Fin m)
                  (posetSkewSeries rk ψ hψ 0 lam μ) *
                MvPowerSeries.rename (Sum.inr : Fin m → Fin 0 ⊕ Fin m)
                  (posetDualSkewSeries rk ψPerp hψPerp m rho μ))) ∧
      (∀ (n : ℕ) (lam rho : Bool),
        seriesFinsum (fun ν : Bool ↦
          MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 0)
              (posetSkewSeries rk ψ hψ n ν rho) *
            MvPowerSeries.rename (Sum.inr : Fin 0 → Fin n ⊕ Fin 0)
              (posetDualSkewSeries rk ψPerp hψPerp 0 ν lam)) =
          (∏ i : Fin n, ∏ j : Fin 0, MvPowerSeries.substPair f (Sum.inl i) (Sum.inr j)) *
            seriesFinsum (fun μ : Bool ↦
              MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 0)
                  (posetSkewSeries rk ψ hψ n lam μ) *
                MvPowerSeries.rename (Sum.inr : Fin 0 → Fin n ⊕ Fin 0)
                  (posetDualSkewSeries rk ψPerp hψPerp 0 rho μ))) ∧
      (posetDownOp rk ψPerp hψPerp (1 : Fin 2)).comp (posetUpOp rk ψ hψ (0 : Fin 2)) ≠
        (MvPowerSeries.seriesSMul f).comp
          ((posetUpOp rk ψ hψ (0 : Fin 2)).comp (posetDownOp rk ψPerp hψPerp (1 : Fin 2))) := by
  intro rk ψ ψPerp f
  have hψ : IsRankedWeight rk ψ := IsRankedWeight.of_finite fun ν lam hne ↦ by
    cases lam <;> cases ν <;> simp_all [ψ, rk]
  have hψPerp : IsDualRankedWeight rk ψPerp := IsDualRankedWeight.of_finite fun lam μ hne ↦ by
    cases μ <;> cases lam <;> simp_all [ψPerp, rk]
  refine ⟨hψ, hψPerp, fun m lam rho ↦ ?_, fun n lam rho ↦ ?_, fun heq ↦ ?_⟩
  · rw [lhs_skew_cauchy_eq_posetInner, rhs_skew_cauchy_eq_posetInner]; simp
  · rw [lhs_skew_cauchy_eq_posetInner, rhs_skew_cauchy_eq_posetInner]; simp
  · have hval := congrArg (fun F ↦ MvPowerSeries.coeff (0 : Fin 2 →₀ ℕ) (posetInner F false))
      (LinearMap.congr_fun heq (posetBasis false))
    rw [LinearMap.comp_apply, posetUpOp_posetBasis, posetDownOp_def, coeff_two_single_step
        (K := ℚ) (by decide : (0 : Fin 2) ≠ 1) _ _ (posetUpStep rk ψ hψ false)
        (posetDownStep rk ψPerp hψPerp) (moduleCoeff_posetUpOnBasis rk ψ hψ 0 false)
        (moduleCoeff_posetDownOnBasis rk ψPerp hψPerp 1) false 0] at hval
    have hstep0 : posetUpStep rk ψ hψ false 0 = Finsupp.single false 1 := by
      ext b; cases b <;> simp [posetUpStep_apply, rk, ψ]
    simp only [Finsupp.coe_zero, Pi.zero_apply, hstep0, Finsupp.linearCombination_single, one_smul,
      posetDownStep_apply, tsub_self, ite_true, ψPerp, le_refl, LinearMap.comp_apply, f,
      LinearMap.zero_apply, posetInner_zero, map_zero] at hval
    exact one_ne_zero hval

/-- Standard Gaussian moments `μ_n = 𝔼[Z^n]` (`Z ~ N(0, 1)`): `1, 0, 1, 0, 3, 0, 15, ...`. -/
def gaussianMoment : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1 : ℚ) * gaussianMoment n

@[simp, grind =] theorem gaussianMoment_zero : gaussianMoment 0 = 1 := by rfl
@[simp, grind =] theorem gaussianMoment_one : gaussianMoment 1 = 0 := by rfl
@[simp, grind =] theorem gaussianMoment_add_two (n : ℕ) :
    gaussianMoment (n + 2) = (n + 1 : ℚ) * gaussianMoment n := by rfl

private lemma gaussianMoment_choose_mul (a s : ℕ) :
    ((a + 1).choose (s + 1) : ℚ) * gaussianMoment (a + 1 - s) =
      (a + 1 : ℚ) * (if s + 1 ≤ a then
        (a.choose (s + 1) : ℚ) * gaussianMoment (a - (s + 1)) else 0) := by
  by_cases hsa : s + 1 ≤ a
  · have hnat : (a + 1).choose (s + 1) * (a - (s + 1) + 1) = (a + 1) * a.choose (s + 1) :=
      Nat.eq_of_mul_eq_mul_right (Nat.succ_pos s) <| by
        calc (a + 1).choose (s + 1) * (a - (s + 1) + 1) * (s + 1)
            = (a + 1).choose (s + 1) * (s + 1) * (a - s) := by
              rw [show a - (s + 1) + 1 = a - s from by omega]; ring
          _ = (a + 1) * (a.choose s * (a - s)) := by rw [← Nat.add_one_mul_choose_eq a s]; ring
          _ = (a + 1) * a.choose (s + 1) * (s + 1) := by rw [← Nat.choose_succ_right_eq a s]; ring
    have hq : ((a + 1).choose (s + 1) : ℚ) * ((a - (s + 1) : ℕ) + 1 : ℚ) =
        (a + 1 : ℚ) * (a.choose (s + 1) : ℚ) := by exact_mod_cast hnat
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hsa hc,
      show a + 1 - s = (a - (s + 1)) + 2 from by omega, gaussianMoment_add_two]
    calc _ = (((a + 1).choose (s + 1) : ℚ) * ((a - (s + 1) : ℕ) + 1 : ℚ)) *
          gaussianMoment (a - (s + 1)) := by ring
      _ = _ := by rw [hq]; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hsa, mul_zero]
    rcases Nat.lt_or_ge (a + 1) (s + 1) with hlt | hle
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    · have : s = a := by omega
      subst this; simp

private lemma gaussianMoment_littlewood_step : ∀ a u : ℕ,
    gaussianMoment (a + u) / (u.factorial : ℚ) = ∑ q ∈ Finset.antidiagonal u,
      (gaussianMoment q.1 / (q.1.factorial : ℚ)) *
        (if q.2 ≤ a then (a.choose q.2 : ℚ) * gaussianMoment (a - q.2) else 0) := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro u; rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rcases a with _ | _ | a
    · simp only [zero_add, Nat.le_zero]
      rw [Finset.sum_eq_single u (fun k hk hne ↦ by
        rw [Finset.mem_range] at hk
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega : k = u) hne, mul_zero]) (by simp)]; simp
    · rcases u with _ | u
      · simp
      · rw [Finset.sum_eq_single u]
        · simp [show 1 + (u + 1) = u + 2 from by ring, Nat.factorial_succ]; field_simp
        · intro k hk hne; rw [Finset.mem_range] at hk
          rcases (show u + 1 - k = 0 ∨ u + 1 - k = 1 ∨ 2 ≤ u + 1 - k by omega) with h | h | h
          · simp [h]
          · exact absurd (by omega : k = u) hne
          · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega), mul_zero]
        · exact fun hu ↦ absurd (Finset.mem_range.mpr (by omega)) hu
    · have hL : gaussianMoment (a + 2 + u) / (u.factorial : ℚ) =
          (a + 1 : ℚ) * (gaussianMoment (a + u) / (u.factorial : ℚ)) +
            if u = 0 then 0 else gaussianMoment (a + 1 + (u - 1)) / ((u - 1).factorial : ℚ) := by
        rw [show a + 2 + u = (a + u) + 2 from by ring, gaussianMoment_add_two]
        rcases u with _ | u
        · simp
        · simp [show a + 1 + u = a + (u + 1) from by ring, Nat.factorial_succ]; field_simp; ring
      have ih0 := ih a (by omega) u
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at ih0
      have hsub : (if u = 0 then (0 : ℚ) else
            gaussianMoment (a + 1 + (u - 1)) / ((u - 1).factorial : ℚ)) =
          ∑ k ∈ Finset.range (u + 1), (if k < u then (gaussianMoment k / (k.factorial : ℚ)) *
            (if u - k - 1 ≤ a + 1 then ((a + 1).choose (u - k - 1) : ℚ) *
              gaussianMoment (a + 1 - (u - k - 1)) else 0) else 0) := by
        rcases u with _ | u
        · simp
        · have ih1 := ih (a + 1) (by omega) u
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at ih1
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
            Nat.add_sub_cancel, ih1, Nat.succ_eq_add_one]
          conv_rhs => rw [Finset.sum_range_succ,
            ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl _), add_zero]
          exact Finset.sum_congr rfl fun k hk ↦ by
            rw [Finset.mem_range] at hk
            rw [ite_eq_left_iff.mpr fun hc ↦ absurd hk hc, show u + 1 - k - 1 = u - k from by omega]
      rw [hL, ih0, Finset.mul_sum, show a + 1 + 1 = a + 2 from rfl, hsub, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hku
      · simp; ring
      · obtain ⟨s, hs⟩ : ∃ s, u - k = s + 1 := ⟨u - k - 1, by omega⟩
        rw [hs, ite_eq_left_iff.mpr fun hc ↦ absurd hku hc, Nat.add_sub_cancel]
        by_cases h1 : s + 1 ≤ a + 2
        · have hch : ((a + 2).choose (s + 1) : ℚ) =
              ((a + 1).choose (s + 1) : ℚ) + ((a + 1).choose s : ℚ) := by
            exact_mod_cast (Nat.choose_succ_succ (a + 1) s).trans (add_comm _ _)
          have hm := gaussianMoment_choose_mul a s
          dsimp only; rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
            ite_eq_left_iff.mpr fun hc ↦ absurd (by omega : s ≤ a + 1) hc,
            show a + 2 - (s + 1) = a + 1 - s from by omega, hch, add_mul, add_mul, hm, mul_add]
          split_ifs <;> ring
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega),
            ite_eq_right_iff.mpr fun hc ↦ absurd hc (by omega)]; ring

private lemma nat_chain_weights :
    let rk : ℕ → ℕ := id
    let ψ : ℕ → ℕ → ℚ := fun b a ↦ if a ≤ b then ((b - a).factorial : ℚ)⁻¹ else 0
    let ψPerp : ℕ → ℕ → ℚ := fun b a ↦ (b.choose a : ℚ)
    ∃ (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp),
      (∀ a k b, posetUpStep rk ψ hψ a k b = if b = a + k then (k.factorial : ℚ)⁻¹ else 0) ∧
      (∀ a k b, posetDownStep rk ψPerp hψPerp a k b =
        if b + k = a then (a.choose b : ℚ) else 0) ∧
      (∀ {M : Type} [AddCommMonoid M] [Module ℚ M] (a k : ℕ) (v : ℕ → M),
        Finsupp.linearCombination ℚ v (posetUpStep rk ψ hψ a k) =
          ((k.factorial : ℚ)⁻¹) • v (a + k)) ∧
      (∀ {M : Type} [AddCommMonoid M] [Module ℚ M] (a k : ℕ) (v : ℕ → M),
        Finsupp.linearCombination ℚ v (posetDownStep rk ψPerp hψPerp a k) =
          if k ≤ a then (a.choose k : ℚ) • v (a - k) else 0) := by
  intro rk ψ ψPerp
  have hψ : IsRankedWeight rk ψ := isRankedWeight_iff.mpr ⟨fun ν lam hne ↦ by
      dsimp only [ψ] at hne; split_ifs at hne with hle; exacts [⟨hle, hle⟩, absurd rfl hne],
    fun lam k ↦ (Set.finite_singleton (lam + k)).subset fun ν hν ↦ by
      rw [Set.mem_ofPred_eq] at hν
      have : lam ≤ ν := by by_contra hn; exact hν.1 (by simp [ψ, hn])
      exact Set.mem_singleton_iff.mpr (by have := hν.2; change ν - lam = k at this; omega)⟩
  have hψPerp : IsDualRankedWeight rk ψPerp := isDualRankedWeight_iff.mpr ⟨fun lam μ hne ↦ by
      have hle : μ ≤ lam := by
        by_contra hn; exact hne (by simp [ψPerp, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hn)])
      exact ⟨hle, hle⟩,
    fun lam k ↦ (Set.finite_singleton (lam - k)).subset fun μ hμ ↦ by
      rw [Set.mem_ofPred_eq] at hμ
      have : μ ≤ lam := by
        by_contra hn; exact hμ.1 (by simp [ψPerp, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hn)])
      exact Set.mem_singleton_iff.mpr (by have := hμ.2; change lam - μ = k at this; omega)⟩
  have hsu : ∀ a k b,
      posetUpStep rk ψ hψ a k b = if b = a + k then (k.factorial : ℚ)⁻¹ else 0 := fun a k b ↦ by
    rw [posetUpStep_apply]; dsimp only [rk, ψ]
    by_cases hb : b = a + k; · subst hb; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, ite_eq_right_iff]; intro hk
      by_cases hle : a ≤ b; · exact absurd (by change b - a = k at hk; omega) hb
      · exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hle
  have hsd : ∀ a k b,
      posetDownStep rk ψPerp hψPerp a k b = if b + k = a then (a.choose b : ℚ) else 0 :=
    fun a k b ↦ by
      rw [posetDownStep_apply]; dsimp only [rk, ψPerp]
      by_cases hb : b + k = a; · simp [hb, show a - b = k from by omega]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, ite_eq_right_iff]; intro hk
        by_cases hba : b ≤ a; · exact absurd (by change a - b = k at hk; omega) hb
        · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hba)]
  refine ⟨hψ, hψPerp, hsu, hsd, fun a k v ↦ ?_, fun a k v ↦ ?_⟩
  · rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single (a + k)]
    · simp [hsu]
    · exact fun b hb hne ↦ by simp [Finsupp.mem_support_iff, hsu, hne] at hb
    · intro hnot; rw [Finsupp.notMem_support_iff, hsu] at hnot
      exact absurd hnot (by simp [Nat.factorial_ne_zero])
  · rw [Finsupp.linearCombination_apply, Finsupp.sum]; split_ifs with hk
    · rw [Finset.sum_eq_single (a - k)]
      · simp [hsd, Nat.sub_add_cancel hk, Nat.choose_symm hk]
      · exact fun b hb hne ↦ absurd (by
          simpa [Finsupp.mem_support_iff, hsd] using hb) fun h ↦ hne (by omega)
      · exact fun hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, zero_smul]
    · exact Finset.sum_eq_zero fun b hb ↦ by
        simp only [Finsupp.mem_support_iff, hsd] at hb
        split_ifs at hb with hba; exacts [absurd (by omega) hk, absurd rfl hb]

private lemma nat_chain_down_up_comm_coeff (a b : ℕ) (e : Fin 2 →₀ ℕ) :
    (if b + e 1 = a + e 0 then ((e 0).factorial : ℚ)⁻¹ * ((a + e 0).choose b : ℚ) else 0) =
      ∑ p ∈ Finset.antidiagonal e,
        (if p.1 0 = p.1 1 then ((p.1 0).factorial : ℚ)⁻¹ else 0) *
          (if p.2 1 ≤ a ∧ b = a - p.2 1 + p.2 0 then
            (a.choose (p.2 1) : ℚ) * ((p.2 0).factorial : ℚ)⁻¹ else 0) := by
  by_cases hbal : b + e 1 = a + e 0
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hbal hc]
    let g0 : ℕ → ℚ := fun m ↦
      ((e 0).factorial : ℚ)⁻¹ * (((e 0).choose m : ℚ) * (a.choose (e 1 - m) : ℚ))
    have hm0 : (∑ p ∈ Finset.antidiagonal e,
          (if p.1 0 = p.1 1 then ((p.1 0).factorial : ℚ)⁻¹ else 0) *
            (if p.2 1 ≤ a ∧ b = a - p.2 1 + p.2 0 then
              (a.choose (p.2 1) : ℚ) * ((p.2 0).factorial : ℚ)⁻¹ else 0)) =
        ∑ m ∈ Finset.range (min (e 0) (e 1) + 1), g0 m := by
      rw [← Finset.sum_filter_of_ne (p :=
        fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ p.1 0 = p.1 1 ∧ p.1 0 ≤ e 0) fun p hp hne ↦ by
        rw [Finset.mem_antidiagonal] at hp
        have h0 : p.1 0 + p.2 0 = e 0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) hp
        have h1 : p.1 1 + p.2 1 = e 1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) hp
        by_contra hn; exact hne (by split_ifs at hne with hpa <;> simp_all; omega)]
      refine Finset.sum_nbij' (fun p ↦ p.1 0)
        (fun m ↦ (Finsupp.single 0 m + Finsupp.single 1 m,
          Finsupp.single 0 (e 0 - m) + Finsupp.single 1 (e 1 - m)))
        (fun p hp ↦ by
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
          have h1 : p.1 1 + p.2 1 = e 1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) hp.1
          exact Finset.mem_range.mpr (by omega))
        (fun m hm ↦ by
          rw [Finset.mem_range] at hm; rw [Finset.mem_filter, Finset.mem_antidiagonal]
          exact ⟨by ext s; fin_cases s <;> simp <;> omega, by simp; omega⟩)
        (fun p hp ↦ by
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
          have h0 : p.1 0 + p.2 0 = e 0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) hp.1
          have h1 : p.1 1 + p.2 1 = e 1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) hp.1
          ext s <;> fin_cases s <;> simp <;> omega)
        (fun _ _ ↦ by simp)
        (fun p hp ↦ by
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
          have h0 : p.1 0 + p.2 0 = e 0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) hp.1
          have h1 : p.1 1 + p.2 1 = e 1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) hp.1
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd hp.2.1 hc,
            show p.2 0 = e 0 - p.1 0 from by omega, show p.2 1 = e 1 - p.1 0 from by omega]
          split_ifs with hpa
          · have hfac : ((e 0).choose (p.1 0) : ℚ) * (p.1 0).factorial *
                (e 0 - p.1 0).factorial = (e 0).factorial := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial hp.2.2
            have : ((p.1 0).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have : ((e 0 - p.1 0).factorial : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have : ((e 0).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            dsimp [g0]; field_simp; rw [← hfac]; ring
          · simp [g0, Nat.choose_eq_zero_of_lt (by omega : a < e 1 - p.1 0)])
    have hdrop : ∑ m ∈ Finset.range (e 1 + 1), g0 m =
        ∑ m ∈ Finset.range (min (e 0) (e 1) + 1), g0 m :=
      (Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot ↦ by
        rw [Finset.mem_range] at hm hnot
        simp [g0, Nat.choose_eq_zero_of_lt (by omega : e 0 < m)]).symm
    have hvand : ((a + e 0).choose (e 1) : ℚ) =
        ∑ m ∈ Finset.antidiagonal (e 1), ((e 0).choose m.1 : ℚ) * (a.choose m.2 : ℚ) := by
      exact_mod_cast by simpa [add_comm] using Nat.add_choose_eq (e 0) a (e 1)
    rw [hm0, ← hdrop, show ∑ m ∈ Finset.range (e 1 + 1), g0 m =
        (∑ m ∈ Finset.antidiagonal (e 1), ((e 0).choose m.1 : ℚ) * (a.choose m.2 : ℚ)) *
          ((e 0).factorial : ℚ)⁻¹ by
      rw [Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [g0]; ring,
      ← hvand, show (a + e 0).choose (e 1) = (a + e 0).choose b by
        rw [show e 1 = (a + e 0) - b from by omega, Nat.choose_symm (by omega : b ≤ a + e 0)]]
    ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hbal]
    symm; refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [Finset.mem_antidiagonal] at hq
    have h0 : q.1 0 + q.2 0 = e 0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) hq
    have h1 : q.1 1 + q.2 1 = e 1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) hq
    split_ifs with hp1 hpa <;> [exact absurd (by omega) hbal; simp; simp; simp]

/-- Joint non-vacuity witness on `P = ℕ` (`rk = id`) over `ℚ`: upward weight
`ψ(b, a) = 1 / (b - a)!` for `a ≤ b` and dual weight `ψPerp(b, a) = Nat.choose b a`,
paired with `f(x, y) = e^{x y}`, `g(x) = e^{x^2 / 2}`, and `φ [m] = gaussianMoment m`. -/
theorem nat_chain_littlewood_witness :
    let rk : ℕ → ℕ := id
    let ψ : ℕ → ℕ → ℚ := fun b a ↦ if a ≤ b then ((b - a).factorial : ℚ)⁻¹ else 0
    let ψPerp : ℕ → ℕ → ℚ := fun b a ↦ (b.choose a : ℚ)
    let f : MvPowerSeries (Fin 2) ℚ := fun e ↦ if e 0 = e 1 then ((e 0).factorial : ℚ)⁻¹ else 0
    let g : MvPowerSeries (Fin 1) ℚ := fun e ↦ gaussianMoment (e 0) / ((e 0).factorial : ℚ)
    let φ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ gaussianMoment
    ∃ (hψ : IsRankedWeight rk ψ) (hψPerp : IsDualRankedWeight rk ψPerp),
      (∀ i j : Fin 2,
        (posetUpOp rk ψ hψ i).comp (posetUpOp rk ψ hψ j) =
          (posetUpOp rk ψ hψ j).comp (posetUpOp rk ψ hψ i)) ∧
      (posetDownOp rk ψPerp hψPerp (1 : Fin 2)).comp (posetUpOp rk ψ hψ (0 : Fin 2)) =
        (MvPowerSeries.seriesSMul f).comp
          ((posetUpOp rk ψ hψ (0 : Fin 2)).comp (posetDownOp rk ψPerp hψPerp (1 : Fin 2))) ∧
      (∀ F : MvPowerSeries (Fin 1) (ℕ →₀ ℚ),
        MvPowerSeries.liftLinear φ (posetUpOp rk ψ hψ 0 F) =
          g * MvPowerSeries.liftLinear φ (posetDownOp rk ψPerp hψPerp 0 F)) ∧
      MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) f = 1 ∧
      MvPowerSeries.coeff (Finsupp.single 0 2) g = 1 / 2 ∧
      posetSkewSeries rk ψ hψ 2 1 0 ≠ 0 := by
  intro rk ψ ψPerp f g φ
  obtain ⟨hψ, hψPerp, hsu, hsd, hup_lin, hdown_lin⟩ := nat_chain_weights
  have hup_comm : ∀ i j : Fin 2,
      (posetUpOp rk ψ hψ i).comp (posetUpOp rk ψ hψ j) =
        (posetUpOp rk ψ hψ j).comp (posetUpOp rk ψ hψ i) := fun i j ↦ by
    by_cases hij : i = j; · subst hij; rfl
    · rw [posetUpOp_def, posetUpOp_def, MvPowerSeries.liftSeriesLinear_comp,
        MvPowerSeries.liftSeriesLinear_comp]
      refine liftSeriesLinear_posetBasis_ext fun a ↦ ext_posetInner fun b ↦ ?_
      rw [← MvPowerSeries.liftSeriesLinear_comp, ← MvPowerSeries.liftSeriesLinear_comp,
        ← posetUpOp_def, ← posetUpOp_def]; ext e
      have hp : ∀ c d : Fin 2, c ≠ d →
          MvPowerSeries.coeff e (posetInner (posetUpOp rk ψ hψ d
            (posetUpOp rk ψ hψ c (posetBasis a))) b) =
            ((e c).factorial : ℚ)⁻¹ * ((e d).factorial : ℚ)⁻¹ *
              (if b = a + e c + e d then 1 else 0) := fun c d hcd ↦ by
        rw [posetUpOp_posetBasis, posetUpOp_def,
          coeff_two_single_step hcd _ _ (posetUpStep rk ψ hψ a) (posetUpStep rk ψ hψ)
            (moduleCoeff_posetUpOnBasis _ _ _ c a) (moduleCoeff_posetUpOnBasis _ _ _ d)]
        change (Finsupp.linearCombination ℚ (fun ν ↦ posetUpStep rk ψ hψ ν (e d))
          (posetUpStep rk ψ hψ a (e c))) b = _
        rw [hup_lin, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hsu]
        by_cases hba : b = a + e c + e d <;> simp [hba, mul_comm]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hp j i (Ne.symm hij), hp i j hij]
      split_ifs with h1 h2 h2 <;> [ring; exact absurd (by omega) h2; exact absurd (by omega) h1;
        ring]
  have hcomm : (posetDownOp rk ψPerp hψPerp (1 : Fin 2)).comp (posetUpOp rk ψ hψ (0 : Fin 2)) =
      (MvPowerSeries.seriesSMul f).comp
        ((posetUpOp rk ψ hψ (0 : Fin 2)).comp (posetDownOp rk ψPerp hψPerp (1 : Fin 2))) := by
    rw [posetDownOp_def, posetUpOp_def, MvPowerSeries.liftSeriesLinear_comp,
      MvPowerSeries.liftSeriesLinear_comp, seriesSMul_comp_liftSeriesLinear]
    refine liftSeriesLinear_posetBasis_ext fun a ↦ ext_posetInner fun b ↦ ?_
    rw [← seriesSMul_comp_liftSeriesLinear, ← MvPowerSeries.liftSeriesLinear_comp,
      ← MvPowerSeries.liftSeriesLinear_comp, ← posetDownOp_def, ← posetUpOp_def]
    simp only [LinearMap.comp_apply, posetInner_seriesSMul]; ext e
    have hdu : MvPowerSeries.coeff e (posetInner (posetDownOp rk ψPerp hψPerp 1
        (posetUpOp rk ψ hψ 0 (posetBasis a))) b) =
        if b + e 1 = a + e 0 then ((e 0).factorial : ℚ)⁻¹ * ((a + e 0).choose b : ℚ) else 0 := by
      rw [posetUpOp_posetBasis, posetDownOp_def,
        coeff_two_single_step (by decide : (0 : Fin 2) ≠ 1) _ _ (posetUpStep rk ψ hψ a)
          (posetDownStep rk ψPerp hψPerp) (moduleCoeff_posetUpOnBasis _ _ _ 0 a)
          (moduleCoeff_posetDownOnBasis _ _ _ 1)]
      change (Finsupp.linearCombination ℚ (fun ν ↦ posetDownStep rk ψPerp hψPerp ν (e 1))
        (posetUpStep rk ψ hψ a (e 0))) b = _
      rw [hup_lin, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hsd]; split_ifs <;> simp
    have hud : ∀ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d (posetInner (posetUpOp rk ψ hψ 0
        (posetDownOp rk ψPerp hψPerp 1 (posetBasis a))) b) =
        if d 1 ≤ a ∧ b = a - d 1 + d 0 then
          (a.choose (d 1) : ℚ) * ((d 0).factorial : ℚ)⁻¹ else 0 := fun d ↦ by
      rw [posetDownOp_posetBasis, posetUpOp_def,
        coeff_two_single_step (by decide : (1 : Fin 2) ≠ 0) _ _ (posetDownStep rk ψPerp hψPerp a)
          (posetUpStep rk ψ hψ) (moduleCoeff_posetDownOnBasis _ _ _ 1 a)
          (moduleCoeff_posetUpOnBasis _ _ _ 0)]
      change (Finsupp.linearCombination ℚ (fun ν ↦ posetUpStep rk ψ hψ ν (d 0))
        (posetDownStep rk ψPerp hψPerp a (d 1))) b = _
      rw [hdown_lin]; by_cases h1 : d 1 ≤ a
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, hsu]
        by_cases h2 : b = a - d 1 + d 0 <;> simp [h1, h2]
      · simp [h1]
    rw [hdu, MvPowerSeries.coeff_mul, Finset.sum_congr rfl fun p _ ↦ by rw [hud p.2]]
    exact nat_chain_down_up_comm_coeff a b e
  have hproj : ∀ F : MvPowerSeries (Fin 1) (ℕ →₀ ℚ),
      MvPowerSeries.liftLinear φ (posetUpOp rk ψ hψ 0 F) =
        g * MvPowerSeries.liftLinear φ (posetDownOp rk ψPerp hψPerp 0 F) := by
    have hop : (MvPowerSeries.liftLinear φ).comp (posetUpOp rk ψ hψ 0) =
        (MvPowerSeries.seriesSMul g).comp
          ((MvPowerSeries.liftLinear φ).comp (posetDownOp rk ψPerp hψPerp 0)) := by
      rw [posetUpOp_def, posetDownOp_def, MvPowerSeries.liftLinear_comp_liftSeriesLinear,
        MvPowerSeries.liftLinear_comp_liftSeriesLinear, seriesSMul_comp_liftSeriesLinear]
      refine liftSeriesLinear_posetBasis_ext fun a ↦ ?_
      rw [← seriesSMul_comp_liftSeriesLinear, ← MvPowerSeries.liftLinear_comp_liftSeriesLinear,
        ← MvPowerSeries.liftLinear_comp_liftSeriesLinear, ← posetUpOp_def, ← posetDownOp_def]
      simp only [LinearMap.comp_apply, MvPowerSeries.seriesSMul_eq_mul_self]; ext e
      have he : e = Finsupp.single 0 (e 0) := Finsupp.ext fun s ↦ by fin_cases s; simp
      rw [he, coeff_liftLinear_posetUpOp_posetBasis]
      change Finsupp.linearCombination ℚ gaussianMoment
        (posetUpStep rk ψ hψ a ((Finsupp.single 0 (e 0)) 0)) = _
      rw [Finsupp.single_eq_same, hup_lin, smul_eq_mul, MvPowerSeries.coeff_mul, ← div_eq_inv_mul]
      have hreidx : (∑ p ∈ Finset.antidiagonal (Finsupp.single (0 : Fin 1) (e 0)),
            MvPowerSeries.coeff p.1 g * MvPowerSeries.coeff p.2
              (MvPowerSeries.liftLinear φ (posetDownOp rk ψPerp hψPerp 0 (posetBasis a)))) =
          ∑ q ∈ Finset.antidiagonal (e 0), (gaussianMoment q.1 / (q.1.factorial : ℚ)) *
            (if q.2 ≤ a then (a.choose q.2 : ℚ) * gaussianMoment (a - q.2) else 0) :=
        Finset.sum_nbij' (fun p ↦ (p.1 0, p.2 0))
          (fun q ↦ (Finsupp.single 0 q.1, Finsupp.single 0 q.2))
          (fun ⟨_, _⟩ hp ↦ Finset.mem_antidiagonal.mpr <| by
            rw [Finset.mem_antidiagonal] at hp
            simpa using congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) hp)
          (fun ⟨_, _⟩ hq ↦ Finset.mem_antidiagonal.mpr <| Finsupp.ext fun s ↦ by
            fin_cases s; simpa using Finset.mem_antidiagonal.mp hq)
          (fun ⟨_, _⟩ _ ↦ Prod.ext (Finsupp.ext fun s ↦ by fin_cases s; simp)
            (Finsupp.ext fun s ↦ by fin_cases s; simp))
          (fun ⟨_, _⟩ _ ↦ Prod.ext (by simp) (by simp))
          fun p _ ↦ by
            have hp2 : p.2 = Finsupp.single 0 (p.2 0) := Finsupp.ext fun s ↦ by fin_cases s; simp
            rw [show MvPowerSeries.coeff p.1 g = gaussianMoment (p.1 0) / ((p.1 0).factorial : ℚ)
              from rfl, hp2, coeff_liftLinear_posetDownOp_posetBasis]
            change _ * Finsupp.linearCombination ℚ gaussianMoment
              (posetDownStep rk ψPerp hψPerp a ((Finsupp.single 0 (p.2 0)) 0)) = _
            rw [Finsupp.single_eq_same, hdown_lin, smul_eq_mul]
      rw [hreidx]; exact gaussianMoment_littlewood_step a (e 0)
    exact LinearMap.congr_fun hop
  refine ⟨hψ, hψPerp, hup_comm, hcomm, hproj, ?_, ?_, ?_⟩
  · have h0 : (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 = 1 := by simp
    have h1 : (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 = 1 := by simp
    change (if _ = _ then _ else 0) = 1; rw [h0, h1]; norm_num
  · change gaussianMoment ((Finsupp.single (0 : Fin 1) 2) 0) /
      (((Finsupp.single (0 : Fin 1) 2) 0).factorial : ℚ) = 1 / 2; norm_num [gaussianMoment]
  · intro hzero
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 1)) hzero
    rw [map_zero, posetSkewSeries_def, posetUpChain_succ, posetUpChain_succ, posetUpChain_zero,
      LinearMap.comp_id, LinearMap.comp_apply, posetUpOp_posetBasis, posetUpOp_def] at hc
    change MvPowerSeries.coeff (Finsupp.single 0 1) (posetInner (MvPowerSeries.liftSeriesLinear
      (Finsupp.linearCombination ℚ (posetUpOnBasis rk ψ hψ 1))
      (posetUpOnBasis rk ψ hψ 0 0)) 1) = 0 at hc
    rw [coeff_two_single_step (by decide : (0 : Fin 2) ≠ 1) (posetUpOnBasis rk ψ hψ 0 0)
      (posetUpOnBasis rk ψ hψ 1) (posetUpStep rk ψ hψ 0) (posetUpStep rk ψ hψ)
      (moduleCoeff_posetUpOnBasis rk ψ hψ 0 0) (moduleCoeff_posetUpOnBasis rk ψ hψ 1)
      1 (Finsupp.single 0 1)] at hc
    change (Finsupp.linearCombination ℚ (fun ν ↦ posetUpStep rk ψ hψ ν ((Finsupp.single 0 1) 1))
      (posetUpStep rk ψ hψ 0 ((Finsupp.single 0 1) 0))) 1 = 0 at hc
    rw [hup_lin] at hc; simp [posetUpStep_apply, rk, ψ] at hc

end CounterexampleAndWitness

end Papers.arxiv_2404_04014
