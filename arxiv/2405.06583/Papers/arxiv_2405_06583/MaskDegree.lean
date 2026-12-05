module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Kruglik, Han Mao Kiah, Son Hoang
   Dau, Eitan Yaakobi, "Private Repair of a Single Erasure in Reed-Solomon Codes",
   arXiv:2405.06583 (v1), https://arxiv.org/abs/2405.06583. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06583.CanonicalRepair
public import Papers.arxiv_2405_06583.HiddenSubspace
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# CRRS Vandermonde Privacy System and Mask-Degree Lower Bound

This module formalizes the Vandermonde linear system and mask-degree impossibility argument in
Section IV (*A Lower Bound on Repair Bandwidth*, equations `\label{system}` and `\label{system2}`)
of Kruglik, Kiah, Dau, and Yaakobi, *"Private Repair of a Single Erasure in Reed-Solomon Codes"*
(`arXiv:2405.06583v1`), together with the Errata 3a counterexample under standard Lean axioms:

1. **Vandermonde linear system (`\label{system}`, `vandermonde_crrs_unique_solution`)**:
   For injective evaluation points $\alpha$, subset $J$ of size $t$, and nonzero denominator values
   $Q : J \to K$, the scalar-query system $Q(u) R(\alpha_u) = \kappa(u)$ ($u \in J$) has a unique
   solution $R \in K[X]_{< t}$ and a unique coefficient vector solving the $t \times t$ Vandermonde
   system.
2. **Mask degree $< t - 1$ impossibility (`crrs_inv_queryQ_deg_lt_not_isTPrivate`,
   `crrs_inv_queryQ_unif_deg_lt_not_isTPrivate`)**:
   When $Q^{(j^*)}(\alpha) = (\alpha - \alpha_{j^*})^{-1}$, $t \ge 2$, and $|I| \ge t + 2$, a
   canonical random repair scheme whose mask polynomials all have degree strictly less than $t - 1$
   (with at least one nonvanishing evaluation $R(\alpha_{j_1}) \neq 0$) cannot be $t$-private.
3. **Errata 3a Counterexample (`errata3a_trivial_Q_deg_zero_counterexample`)**:
   Without a non-degeneracy hypothesis on $Q^{(j^*)}$, taking $Q \equiv 1$ and $R \equiv 1$
   ($\deg R = 0 < t - 1$) on $[4, 2]_{\mathbb{F}_4}$ over $\mathbb{F}_2$ yields a valid CRRS
   that is $3$-private (and $2$-private) with evaluation-matrix bandwidth $4 < 6 = b_{\min}$.
-/

public section

open scoped ENNReal Matrix
open Polynomial TauCeti InformationTheory

namespace Papers.arxiv_2405_06583

/-! ### Part 1: Vandermonde Linear System (`\label{system}`) and Degree Bound -/

section VandermondeAndDegreeBound

/-- **Vandermonde linear system (`\label{system}`, `full_version.tex:593-608`)**: for any
injective evaluation map $\alpha : \iota \to K$, subset $J \subseteq \iota$ of size $t$,
enumeration $e : \mathrm{Fin}\, t \simeq J$, nonzero denominator values $Q : J \to K$, and
observed queries $\kappa : J \to K$, there exists a unique polynomial $R \in K[X]_{< t}$ solving
$Q(u) R(\alpha_u) = \kappa(u)$ for all $u \in J$, and a unique coefficient vector solving the
associated $t \times t$ Vandermonde linear system. -/
theorem vandermonde_crrs_unique_solution {K ι : Type*} [Field K]
    {α : ι → K} (hα : Function.Injective α) {t : ℕ}
    {J : Finset ι} (e : Fin t ≃ J) (Q κ : J → K) (hQ : ∀ u : J, Q u ≠ 0) :
    (∃! R : Polynomial.degreeLT K t, ∀ u : J, Q u * R.1.eval (α u.1) = κ u) ∧
      (∃! c : Fin t → K,
        Matrix.vandermonde (fun r ↦ α (e r).1) *ᵥ c = fun r ↦ κ (e r) / Q (e r)) := by
  classical
  have hcardJ : J.card = t := by
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · let y : ι → K := fun x ↦ if hx : x ∈ J then κ ⟨x, hx⟩ / Q ⟨x, hx⟩ else 0
    let P : K[X] := Lagrange.interpolate J α y
    have hP : P ∈ Polynomial.degreeLT K t := by
      rw [mem_degreeLT]
      exact (Lagrange.degree_interpolate_lt y hα.injOn).trans_le (by rw [hcardJ])
    refine ⟨⟨P, hP⟩, fun u ↦ ?_, fun R' hR' ↦ ?_⟩
    · have hev := Lagrange.eval_interpolate_at_node y hα.injOn u.2
      dsimp [P, y] at hev
      split_ifs at hev with hu
      · rw [hev, mul_div_cancel₀ _ (hQ u)]
      · exact absurd u.2 hu
    · have hsub : R'.1 - P ∈ Polynomial.degreeLT K t := Submodule.sub_mem _ R'.2 hP
      have heval0 : ∀ x ∈ J.image α, (R'.1 - P).eval x = 0 := by
        intro x hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        have h1 := hR' ⟨u, hu⟩
        have h2 := Lagrange.eval_interpolate_at_node y hα.injOn hu
        dsimp [P, y] at h2
        split_ifs at h2
        have hR'u : R'.1.eval (α u) = κ ⟨u, hu⟩ / Q ⟨u, hu⟩ :=
          eq_div_of_mul_eq (hQ ⟨u, hu⟩) ((mul_comm _ _).trans h1)
        rw [eval_sub, hR'u, h2, sub_self]
      have hdeg_lt : (R'.1 - P).degree < (J.image α).card := by
        rw [Finset.card_image_of_injective J hα, hcardJ]
        exact mem_degreeLT.mp hsub
      have hzero := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (J.image α) hdeg_lt
        heval0
      exact Subtype.ext (sub_eq_zero.mp hzero)
  · let v : Fin t → K := fun r ↦ α (e r).1
    have hv : Function.Injective v := hα.comp (Subtype.val_injective.comp e.injective)
    let V : Matrix (Fin t) (Fin t) K := Matrix.vandermonde v
    have hdet : IsUnit V.det := (Matrix.det_vandermonde_ne_zero_iff.mpr hv).isUnit
    let rhs : Fin t → K := fun r ↦ κ (e r) / Q (e r)
    refine ⟨V⁻¹ *ᵥ rhs, ?_, fun c hc ↦ ?_⟩
    · change V *ᵥ (V⁻¹ *ᵥ rhs) = rhs
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hdet, Matrix.one_mulVec]
    · have hmul := congrArg (V⁻¹ *ᵥ ·) hc
      change V⁻¹ *ᵥ (V *ᵥ c) = V⁻¹ *ᵥ rhs at hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hdet, Matrix.one_mulVec] at hmul
      exact hmul

/-- **CRRS mask-degree $< t - 1$ impossibility (`full_version.tex:603-616`)**: for
Construction II's denominator $Q^{(j^*)}(\alpha) = (\alpha - \alpha_{j^*})^{-1}$ with $t \ge 2$
and $|I| \ge t + 2$, if every support mask polynomial $R$ has degree strictly less than $t - 1$
and at least one target/draw has $R(\alpha_{j_1}) \neq 0$, then the CRRS is not $t$-private. -/
theorem crrs_inv_queryQ_deg_lt_not_isTPrivate {B K ι ιB : Type*}
    [Field B] [Field K] [Algebra B K] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → K} {hα : Function.Injective α} {k t : ℕ}
    (ht : 2 ≤ t) (hn : t + 2 ≤ Fintype.card ι)
    (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (hQ : ∀ jStar x, S.queryQ jStar x = (x - α jStar)⁻¹)
    (hdeg : ∀ (jStar : ι) (r : S.Rand jStar),
      r ∈ (S.randPMF jStar).support → S.maskPoly jStar r ∈ Polynomial.degreeLT K (t - 1))
    (hne : ∃ (j₁ : ι) (r₁ : S.Rand j₁),
      r₁ ∈ (S.randPMF j₁).support ∧ (S.maskPoly j₁ r₁).eval (α j₁) ≠ 0) :
    ¬ S.IsTPrivate t := by
  classical
  intro hpriv
  obtain ⟨j₁, r₁, hr₁_supp, hr₁_ne⟩ := hne
  have herase_card : t + 1 ≤ (Finset.univ.erase j₁).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ]
    omega
  obtain ⟨J, hJ_sub, hJ_card⟩ :=
    Finset.exists_subset_card_eq (Nat.le_trans (Nat.le_succ t) herase_card)
  have hj₁_not : j₁ ∉ J := fun h ↦ (Finset.mem_erase.mp (hJ_sub h)).1 rfl
  have hsdiff_pos : 0 < (Finset.univ.erase j₁ \ J).card := by
    rw [Finset.card_sdiff_of_subset hJ_sub]
    omega
  obtain ⟨j₂, hj₂_mem⟩ := Finset.card_pos.mp hsdiff_pos
  have hj₂_ne : j₂ ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj₂_mem).1).1
  have hj₂_not : j₂ ∉ J := (Finset.mem_sdiff.mp hj₂_mem).2
  let qObs : J → K := fun u ↦ S.scalarQuery j₁ r₁ ⟨u.1, fun h ↦ hj₁_not (h ▸ u.2)⟩
  rw [CanonicalRandomRepairScheme.isTPrivate_iff_marginal_eq] at hpriv
  have hmarg := hpriv J hJ_card.le qObs j₁ j₂ hj₁_not hj₂_not
  have hr₁_mem : r₁ ∈ S.marginalCoalitionEvent j₁ hj₁_not qObs :=
    (CanonicalRandomRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mpr fun _ ↦ rfl
  have hpos₁ : (S.randPMF j₁).toOuterMeasure (S.marginalCoalitionEvent j₁ hj₁_not qObs) ≠ 0 := by
    intro h0
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left] at h0
    exact h0 hr₁_supp hr₁_mem
  have hempty₂ : ∀ r₂ ∈ S.marginalCoalitionEvent j₂ hj₂_not qObs,
      r₂ ∉ (S.randPMF j₂).support := by
    intro r₂ hr₂ hr₂_supp
    set R₁ : K[X] := S.maskPoly j₁ r₁
    set R₂ : K[X] := S.maskPoly j₂ r₂
    have hR₁ : R₁ ∈ Polynomial.degreeLT K (t - 1) := hdeg j₁ r₁ hr₁_supp
    have hR₂ : R₂ ∈ Polynomial.degreeLT K (t - 1) := hdeg j₂ r₂ hr₂_supp
    let H : K[X] := (X - C (α j₁)) * R₂ - (X - C (α j₂)) * R₁
    have hmul_deg : ∀ (a : K) (R : K[X]), R ∈ Polynomial.degreeLT K (t - 1) →
        (X - C a) * R ∈ Polynomial.degreeLT K t := by
      intro a R hR
      by_cases hR0 : R = 0
      · rw [hR0, mul_zero]
        exact Submodule.zero_mem _
      · have hXne : (X - C a : K[X]) ≠ 0 := X_sub_C_ne_zero a
        have hprod_ne : (X - C a) * R ≠ 0 := mul_ne_zero hXne hR0
        have hR_nat : R.natDegree < t - 1 :=
          (natDegree_lt_iff_degree_lt hR0).mpr (mem_degreeLT.mp hR)
        rw [mem_degreeLT, degree_eq_natDegree hprod_ne, natDegree_mul hXne hR0,
          natDegree_X_sub_C, Nat.cast_lt]
        omega
    have hH_deg : H ∈ Polynomial.degreeLT K t :=
      Submodule.sub_mem _ (hmul_deg (α j₁) R₂ hR₂) (hmul_deg (α j₂) R₁ hR₁)
    have hH_eval : ∀ x ∈ J.image α, H.eval x = 0 := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have h12 := (CanonicalRandomRepairScheme.mem_marginalCoalitionEvent _ _ _ _ _).mp hr₂ ⟨u, hu⟩
      dsimp only [qObs] at h12
      rw [CanonicalRandomRepairScheme.scalarQuery_apply,
        CanonicalRandomRepairScheme.scalarQuery_apply, hQ j₂, hQ j₁] at h12
      have hd₁ : α u - α j₁ ≠ 0 := sub_ne_zero.mpr (hα.ne fun h ↦ hj₁_not (h ▸ hu))
      have hd₂ : α u - α j₂ ≠ 0 := sub_ne_zero.mpr (hα.ne fun h ↦ hj₂_not (h ▸ hu))
      have hclear := congrArg ((α u - α j₁) * (α u - α j₂) * ·) h12
      have hL : (α u - α j₁) * (α u - α j₂) * ((α u - α j₂)⁻¹ * R₂.eval (α u)) =
          (α u - α j₁) * R₂.eval (α u) := by
        rw [mul_assoc, ← mul_assoc (α u - α j₂) _, mul_inv_cancel₀ hd₂, one_mul]
      have hR' : (α u - α j₁) * (α u - α j₂) * ((α u - α j₁)⁻¹ * R₁.eval (α u)) =
          (α u - α j₂) * R₁.eval (α u) := by
        calc (α u - α j₁) * (α u - α j₂) * ((α u - α j₁)⁻¹ * R₁.eval (α u))
            = (α u - α j₂) * ((α u - α j₁) * (α u - α j₁)⁻¹) * R₁.eval (α u) := by ring
          _ = (α u - α j₂) * R₁.eval (α u) := by rw [mul_inv_cancel₀ hd₁, mul_one]
      dsimp [H, R₁, R₂]
      simp only [eval_sub, eval_mul, eval_X, eval_C]
      rw [hL, hR'] at hclear
      exact sub_eq_zero.mpr hclear
    have hdeg_J : H.degree < (J.image α).card := by
      rw [Finset.card_image_of_injective J hα, hJ_card]
      exact mem_degreeLT.mp hH_deg
    have hH0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (J.image α) hdeg_J hH_eval
    have hH_j₁ := congrArg (Polynomial.eval (α j₁)) hH0
    simp only [H, eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul, zero_sub,
      eval_zero, neg_eq_zero] at hH_j₁
    have hdiff : α j₁ - α j₂ ≠ 0 := sub_ne_zero.mpr (hα.ne hj₂_ne.symm)
    exact hr₁_ne ((mul_eq_zero.mp hH_j₁).resolve_left hdiff)
  have hzero₂ : (S.randPMF j₂).toOuterMeasure (S.marginalCoalitionEvent j₂ hj₂_not qObs) = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro r₂ hr₂_supp hr₂
    exact hempty₂ r₂ hr₂ hr₂_supp
  exact hpos₁ (hmarg.trans hzero₂)

/-- Specialization of `crrs_inv_queryQ_deg_lt_not_isTPrivate` to `secretSharingCRRS` at mask
degree bound `d ≤ t - 1` (`1 ≤ d`, `t ≥ 2`, `|I| ≥ t + 2`): sampling $R \sim \mathrm{Unif}(
\mathrm{ValidMaskPoly}\, K\, d\, \alpha_{j^*})$ violates $t$-privacy. -/
theorem crrs_inv_queryQ_unif_deg_lt_not_isTPrivate {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ιB]
    {α : ι → K} (hα : Function.Injective α) (W : Submodule B K) (u : Module.Basis ιB B K)
    {k d t : ℕ} (hd : 1 ≤ d) (hdt : d ≤ t - 1) (ht : 2 ≤ t) (hn : t + 2 ≤ Fintype.card ι)
    (hk : Fintype.card B ^ Module.finrank B W + d - 1 ≤ Fintype.card ι - k) :
    ¬ (secretSharingCRRS hα W u k hd hk).IsTPrivate t := by
  obtain ⟨j₁⟩ := ‹Nonempty ι›
  let r₁ : ValidMaskPoly K d (α j₁) := ⟨⟨1, mem_degreeLT.mpr
    (degree_one_le.trans_lt (WithBot.coe_pos.mpr hd))⟩, by simp⟩
  refine crrs_inv_queryQ_deg_lt_not_isTPrivate ht hn (secretSharingCRRS hα W u k hd hk)
    (secretSharingCRRS_queryQ hα W u k hd hk) (fun jStar r _ ↦ ?_)
    ⟨j₁, r₁, ?_, by rw [secretSharingCRRS_maskPoly]; simp [r₁]⟩
  · exact mem_degreeLT.mpr ((mem_degreeLT.mp r.1.2).trans_le (Nat.cast_le.mpr hdt))
  · change r₁ ∈ (@uniformPMF (ValidMaskPoly K d (α j₁)) inferInstance
      (nonempty_validMaskPoly hd (α j₁))).support
    rw [@support_uniformPMF (ValidMaskPoly K d (α j₁)) inferInstance
      (nonempty_validMaskPoly hd (α j₁))]
    exact Set.mem_univ _

end VandermondeAndDegreeBound

/-! ### Part 2: Errata 3a Counterexample ($Q \equiv 1, R \equiv 1$ on $[4, 2]_{\mathbb{F}_4}$) -/

section Errata3a

/-- Local primality witness for $p = 2$ in Errata 3a. -/
local instance instFactPrimeTwoMaskDegree : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Local finite-type instance on $\mathbb{F}_4 = \mathrm{GF}(2^2)$ in Errata 3a. -/
noncomputable local instance instFintypeGF22MaskDegree : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite _

private lemma fin2_eq_maskDegree (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma fin4_eq_maskDegree (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma finrank_span_one_top_of_not_in_prime
    {v : GaloisField 2 2} (hv0 : v ≠ 0) (hv1 : v ≠ 1) :
    Submodule.span (ZMod 2) (Set.range ![1, v]) = ⊤ := by
  have hchar : ∀ x : GaloisField 2 2, x + x = 0 := fun x ↦ by
    have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
    calc x + x = 2 * x := (two_mul x).symm
      _ = 0 := by rw [h2, zero_mul]
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hli : LinearIndependent (ZMod 2) (![1, v] : Fin 2 → GaloisField 2 2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • (1 : GaloisField 2 2) + g 1 • v = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra hg1_ne
      have hg1_one : g 1 = 1 := (hz2 (g 1)).resolve_left hg1_ne
      rw [hg1_one, one_smul] at hsum
      rcases hz2 (g 0) with hg0_0 | hg0_1
      · rw [hg0_0, zero_smul, zero_add] at hsum
        exact hv0 hsum
      · rw [hg0_1, one_smul] at hsum
        have h1v : (1 : GaloisField 2 2) = v := by
          have := congrArg (· + v) hsum
          simpa [add_assoc, hchar] using this
        exact hv1 h1v.symm
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, Algebra.smul_def, mul_one] at hsum
      exact FaithfulSMul.algebraMap_injective (ZMod 2) (GaloisField 2 2)
        (hsum.trans (map_zero _).symm)
    fin_cases i
    · exact hg0
    · exact hg1
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by decide)
  exact Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, hfin])

private lemma finrank_span_one_zero_or_one {v : GaloisField 2 2} (hv : v = 0 ∨ v = 1) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range ![1, v])) = 1 := by
  have hsp : Submodule.span (ZMod 2) (Set.range ![1, v]) =
      Submodule.span (ZMod 2) {(1 : GaloisField 2 2)} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span (Set.mem_singleton 1)
      · rcases hv with rfl | rfl
        · exact Submodule.zero_mem _
        · exact Submodule.subset_span (Set.mem_singleton 1)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨0, rfl⟩
  rw [hsp]
  exact finrank_span_singleton (one_ne_zero : (1 : GaloisField 2 2) ≠ 0)

/-- **Errata 3a Counterexample (`full_version.tex:603-616`)**: without a non-degeneracy hypothesis
on $Q^{(j^*)}$, the paper's general claim that every $t$-private CRRS requires $\deg R \ge t - 1$
and bandwidth $\ge b_{\min}$ fails: on $[4, 2]_{\mathbb{F}_4}$ over $\mathbb{F}_2$ with
$Q \equiv 1$, $R \equiv 1$ ($\deg R = 0$), $P_1 = 1$, $P_2^{(0)} = \xi(X - 1)$, $P_2^{(1)} =
\xi X$, and $P_2^{(\xi)} = P_2^{(\xi^2)} = X$, we obtain a valid CRRS that is $3$-private (and
$2$-private) wrt scalar queries with evaluation-matrix bandwidth $4 < 6 = b_{\min}$. -/
theorem errata3a_trivial_Q_deg_zero_counterexample :
    ∃ (α : Fin 4 → GaloisField 2 2) (hα : Function.Injective α)
      (S : CanonicalRandomRepairScheme (ZMod 2) (GaloisField 2 2) (Fin 4) (Fin 2) hα 2),
      (∀ jStar r, (S.maskPoly jStar r).natDegree = 0) ∧
      S.IsTPrivate 3 ∧
      S.IsTPrivate 2 ∧
      (∀ (jStar : Fin 4) (r : S.Rand jStar),
        r ∈ (S.randPMF jStar).support →
        IsLinearRepairEvalMatrix (reedSolomonCode α 2) (ZMod 2) jStar
          (S.evalMatrix jStar r) 4 ∧
          S.rowBandwidth jStar r = 4) ∧
      (4 : ℤ) < dauMilenkovicBound 2 3 (dauMilenkovicL 4 4 3) := by
  classical
  obtain ⟨ξ, _u, hξ_eq, _, _, hα, hnodal, _, _⟩ := example1_systematic_f4
  let α : Fin 4 → GaloisField 2 2 := ![0, 1, ξ, ξ ^ 2]
  have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
  have hchar : ∀ x : GaloisField 2 2, x + x = 0 := fun x ↦ by
    calc x + x = 2 * x := (two_mul x).symm
      _ = 0 := by rw [h2, zero_mul]
  have hsub : ∀ x y : GaloisField 2 2, x - y = x + y := fun x y ↦ by
    apply sub_eq_of_eq_add
    rw [add_assoc, hchar, add_zero]
  have hξ2 : ξ ^ 2 = 1 + ξ := by
    apply eq_of_sub_eq_zero
    rw [hsub]
    linear_combination hξ_eq
  have hξ3 : ξ ^ 3 = 1 := by
    calc ξ ^ 3 = ξ * ξ ^ 2 := by ring
      _ = ξ * (1 + ξ) := by rw [hξ2]
      _ = ξ ^ 2 + ξ := by ring
      _ = 1 + (ξ + ξ) := by rw [hξ2]; ring
      _ = 1 := by rw [hchar, add_zero]
  have hξ0 : ξ ≠ 0 := fun h0 ↦ by
    rw [h0] at hξ_eq
    norm_num at hξ_eq
  have hξ1 : ξ ≠ 1 := fun h1 ↦ by
    rw [h1] at hξ_eq
    have h11 : (1 : GaloisField 2 2) ^ 2 + 1 + 1 = 1 + (1 + 1) := by ring
    rw [h11, hchar, add_zero] at hξ_eq
    exact one_ne_zero hξ_eq
  have hξ2_0 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ0
  have hξ2_1 : ξ ^ 2 ≠ 1 := fun h1 ↦ by
    rw [hξ2] at h1
    have h' := congrArg ((1 : GaloisField 2 2) + ·) h1
    simp only [← add_assoc, hchar, zero_add] at h'
    exact hξ0 h'
  let P : Fin 4 → Fin 2 → (GaloisField 2 2)[X] := fun jStar i ↦
    match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => match jStar with
      | ⟨0, _⟩ => C ξ * (X - 1)
      | ⟨1, _⟩ => C ξ * X
      | ⟨2, _⟩ => X
      | ⟨3, _⟩ => X
  have hP_deg : ∀ jStar i, P jStar i ∈ Polynomial.degreeLT (GaloisField 2 2) 2 := by
    intro jStar i
    rw [mem_degreeLT]
    rcases fin2_eq_maskDegree i with rfl | rfl
    · exact degree_one_le.trans_lt (by norm_num)
    · rcases fin4_eq_maskDegree jStar with rfl | rfl | rfl | rfl
      · change (C ξ * (X - 1)).degree < ((2 : ℕ) : WithBot ℕ)
        rw [← smul_eq_C_mul, ← mem_degreeLT]
        exact Submodule.smul_mem _ _
          (mem_degreeLT.mpr ((degree_X_sub_C (1 : GaloisField 2 2)).le.trans_lt (by norm_num)))
      · change (C ξ * X).degree < ((2 : ℕ) : WithBot ℕ)
        rw [← smul_eq_C_mul, ← mem_degreeLT]
        exact Submodule.smul_mem _ _ (mem_degreeLT.mpr (degree_X_le.trans_lt (by norm_num)))
      · exact degree_X_le.trans_lt (by norm_num)
      · exact degree_X_le.trans_lt (by norm_num)
  let evalCol : Fin 4 → Fin 4 → GaloisField 2 2 := fun jStar j ↦ (P jStar 1).eval (α j)
  have hval0 : evalCol 0 0 = ξ ∧ evalCol 0 1 = 0 ∧ evalCol 0 2 = 1 ∧ evalCol 0 3 = ξ ^ 2 := by
    simp only [evalCol, P, α, eval_mul, eval_C, eval_sub, eval_X, eval_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, by simp, ?_, ?_⟩
    · rw [hsub, zero_add, mul_one]
    · rw [hsub, add_comm ξ 1, ← hξ2]
      calc ξ * ξ ^ 2 = ξ ^ 3 := by ring
        _ = 1 := hξ3
    · rw [hsub]
      conv_lhs => rw [hξ2, add_comm (1 : GaloisField 2 2) ξ, add_assoc, hchar, add_zero]
      ring
  have hval1 : evalCol 1 0 = 0 ∧ evalCol 1 1 = ξ ∧ evalCol 1 2 = ξ ^ 2 ∧ evalCol 1 3 = 1 := by
    simp only [evalCol, P, α, eval_mul, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨by simp, by simp, by ring, ?_⟩
    calc ξ * ξ ^ 2 = ξ ^ 3 := by ring
      _ = 1 := hξ3
  have hval2 : evalCol 2 0 = 0 ∧ evalCol 2 1 = 1 ∧ evalCol 2 2 = ξ ∧ evalCol 2 3 = ξ ^ 2 := by
    simp [evalCol, P, α]
  have hval3 : evalCol 3 0 = 0 ∧ evalCol 3 1 = 1 ∧ evalCol 3 2 = ξ ∧ evalCol 3 3 = ξ ^ 2 := by
    simp [evalCol, P, α]
  have hspan_top : ∀ jStar : Fin 4,
      Submodule.span (ZMod 2) (Set.range fun i : Fin 2 ↦
        (grsNodalUnit hα jStar : GaloisField 2 2) * (P jStar i).eval (α jStar)) = ⊤ := by
    intro jStar
    have hrange : (Set.range fun i : Fin 2 ↦
        (grsNodalUnit hα jStar : GaloisField 2 2) * (P jStar i).eval (α jStar)) =
        Set.range ![1, evalCol jStar jStar] := by
      ext x
      simp only [Set.mem_range, evalCol, hnodal jStar, one_mul]
      refine exists_congr fun i ↦ ?_
      rcases fin2_eq_maskDegree i with rfl | rfl
      · simp [P]
      · rfl
    rw [hrange]
    rcases fin4_eq_maskDegree jStar with rfl | rfl | rfl | rfl
    · rw [hval0.1]
      exact finrank_span_one_top_of_not_in_prime hξ0 hξ1
    · rw [hval1.2.1]
      exact finrank_span_one_top_of_not_in_prime hξ0 hξ1
    · rw [hval2.2.2.1]
      exact finrank_span_one_top_of_not_in_prime hξ0 hξ1
    · rw [hval3.2.2.2]
      exact finrank_span_one_top_of_not_in_prime hξ2_0 hξ2_1
  let S : CanonicalRandomRepairScheme (ZMod 2) (GaloisField 2 2) (Fin 4) (Fin 2) hα 2 :=
    { polyP := P
      queryQ := fun _ _ ↦ 1
      Rand := fun _ ↦ ULift Unit
      randPMF := fun _ ↦ uniformPMF (ULift Unit)
      maskPoly := fun _ _ ↦ 1
      parityPoly := fun jStar _ i ↦ P jStar i
      parityPoly_mem_degreeLT := fun jStar _ i ↦ by
        simpa [Fintype.card_fin] using hP_deg jStar i
      parityPoly_eval_ne := fun _ _ _ _ _ ↦ by simp
      target_row_span_top := fun jStar _ _ ↦ hspan_top jStar }
  have hpriv3 : S.IsTPrivate 3 := by
    rw [CanonicalRandomRepairScheme.isTPrivate_iff_marginal_eq]
    intro J _ qObs j₁ j₂ hj₁ hj₂
    have heq : S.marginalCoalitionEvent j₁ hj₁ qObs = S.marginalCoalitionEvent j₂ hj₂ qObs := by
      refine Set.ext fun ⟨⟨⟩⟩ ↦ ?_
      rw [CanonicalRandomRepairScheme.mem_marginalCoalitionEvent,
        CanonicalRandomRepairScheme.mem_marginalCoalitionEvent]
      simp only [CanonicalRandomRepairScheme.scalarQuery_apply, S]
    rw [heq]
  have hpriv2 : S.IsTPrivate 2 := by
    rw [CanonicalRandomRepairScheme.isTPrivate_iff_marginal_eq] at hpriv3 ⊢
    intro J hJ
    exact hpriv3 J (hJ.trans (by decide))
  have hrow_rk : ∀ jStar j : Fin 4, j ≠ jStar →
      Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range (S.evalMatrix jStar (ULift.up ()) j))) =
        if (jStar = 0 ∧ (j = 1 ∨ j = 2)) ∨ (jStar = 1 ∧ (j = 0 ∨ j = 3)) ∨
           ((jStar = 2 ∨ jStar = 3) ∧ (j = 0 ∨ j = 1)) then 1 else 2 := by
    intro jStar j hj
    have hrange : Set.range (S.evalMatrix jStar (ULift.up ()) j) =
        Set.range ![1, evalCol jStar j] := by
      ext x
      simp only [Set.mem_range, CanonicalRandomRepairScheme.evalMatrix_apply, S, hnodal j, one_mul,
        evalCol]
      refine exists_congr fun i ↦ ?_
      rcases fin2_eq_maskDegree i with rfl | rfl
      · simp [P]
      · rfl
    rw [hrange]
    have hfin2 : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by decide)
    rcases fin4_eq_maskDegree jStar with rfl | rfl | rfl | rfl <;>
      rcases fin4_eq_maskDegree j with rfl | rfl | rfl | rfl
    · exact absurd rfl hj
    · rw [hval0.2.1]
      exact finrank_span_one_zero_or_one (Or.inl rfl)
    · rw [hval0.2.2.1]
      exact finrank_span_one_zero_or_one (Or.inr rfl)
    · rw [hval0.2.2.2, finrank_span_one_top_of_not_in_prime hξ2_0 hξ2_1, finrank_top, hfin2]
      decide
    · rw [hval1.1]
      exact finrank_span_one_zero_or_one (Or.inl rfl)
    · exact absurd rfl hj
    · rw [hval1.2.2.1, finrank_span_one_top_of_not_in_prime hξ2_0 hξ2_1, finrank_top, hfin2]
      decide
    · rw [hval1.2.2.2]
      exact finrank_span_one_zero_or_one (Or.inr rfl)
    · rw [hval2.1]
      exact finrank_span_one_zero_or_one (Or.inl rfl)
    · rw [hval2.2.1]
      exact finrank_span_one_zero_or_one (Or.inr rfl)
    · exact absurd rfl hj
    · rw [hval2.2.2.2, finrank_span_one_top_of_not_in_prime hξ2_0 hξ2_1, finrank_top, hfin2]
      decide
    · rw [hval3.1]
      exact finrank_span_one_zero_or_one (Or.inl rfl)
    · rw [hval3.2.1]
      exact finrank_span_one_zero_or_one (Or.inr rfl)
    · rw [hval3.2.2.1, finrank_span_one_top_of_not_in_prime hξ0 hξ1, finrank_top, hfin2]
      decide
    · exact absurd rfl hj
  have hbw4 : ∀ jStar : Fin 4, S.rowBandwidth jStar (ULift.up ()) = 4 := by
    intro jStar
    rw [CanonicalRandomRepairScheme.rowBandwidth_def,
      Finset.sum_congr rfl fun j hj ↦ hrow_rk jStar j (Finset.ne_of_mem_erase hj)]
    rcases fin4_eq_maskDegree jStar with rfl | rfl | rfl | rfl <;> decide
  have hdm6 : dauMilenkovicBound 2 3 (dauMilenkovicL 4 4 3) = 6 := by
    have h := dauMilenkovicBound_eq_of_eq_pow (qB := 2) (n := 4) (k' := 3) (ℓ := 2) (m := 0)
      (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
    simpa using h
  refine ⟨α, hα, S, fun _ _ ↦ natDegree_one, hpriv3, hpriv2, fun jStar r hr ↦ ?_, by omega⟩
  rcases r with ⟨⟨⟩⟩
  have hbw_eq : S.rowBandwidth jStar (ULift.up ()) = 4 := hbw4 jStar
  refine ⟨?_, hbw_eq⟩
  conv_rhs => rw [← hbw_eq]
  exact S.isLinearRepairEvalMatrix (by simp) jStar hr

end Errata3a

end Papers.arxiv_2405_06583
