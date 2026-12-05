module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Morandin, Dorothea Hinsen,
   "Dissipative energy functionals of passive linear time-varying systems", arXiv:2412.16347,
   https://arxiv.org/abs/2412.16347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16347.QLFactorization
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Theorem 5.1: Kernel Chains, Rank Monotonicity, and Constant-Congruence Block Form

This module formalizes Theorem 5.1 (`thm:nullspaceDec`) of Riccardo Morandin and Dorothea Hinsen,
*Dissipative energy functionals of passive linear time-varying systems* (`arXiv:2412.16347`),
using only standard Lean axioms:

* Finite-dimensional basis compatible with a totally ordered chain of subspaces
  (`exists_basis_of_submodule_chain`),
* Theorem 5.1(1) (`nullspaceDec_ker_chain`),
* Counterexample to the literal non-strict inequality `t_{-1} ≤ t₀ ≤ t₁`
  (`nullspaceDec_rank_chain_literal_counterexample`),
* Counterexample to the literal left-limit rank identity
  `rank(lim_{s→t⁻} Q(s)) = lim_{s→t⁻} rank(Q(s))`
  (`nullspaceDec_leftLim_rank_literal_counterexample`),
* Theorem 5.1(2) repaired (`nullspaceDec_rank_chain`, `nullspaceDec_rank_antitone`,
  `nullspaceDec_rank_tendsto_right`, `nullspaceDec_rank_tendsto_left`),
* Theorem 5.1(3) repaired (`nullspaceDec_constant_congruence`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16347

open Filter Matrix MeasureTheory Set Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal

/-! ### Basis compatible with a chain of subspaces -/

/-- Strong-induction worker: for any submodule `V` of dimension `d` and any totally ordered chain
`𝒞` of submodules contained in `V`, there exists a linearly independent family `v : Fin d → E`
spanning `V` such that every `W ∈ 𝒞` is spanned by the prefix `{v i | i.1 < finrank W}`. -/
private theorem exists_li_spanning_of_chain {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] :
    ∀ d : ℕ, ∀ (V : Submodule ℂ E), Module.finrank ℂ V = d →
      ∀ (𝒞 : Set (Submodule ℂ E)),
        (∀ W ∈ 𝒞, W ≤ V) →
        (∀ W₁ ∈ 𝒞, ∀ W₂ ∈ 𝒞, W₁ ≤ W₂ ∨ W₂ ≤ W₁) →
        ∃ v : Fin d → E, LinearIndependent ℂ v ∧ Submodule.span ℂ (Set.range v) = V ∧
          ∀ W ∈ 𝒞, W = Submodule.span ℂ (v '' {i : Fin d | i.1 < Module.finrank ℂ W}) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V hVd 𝒞 h𝒞V hchain
    let 𝒞' : Set (Submodule ℂ E) := {W ∈ 𝒞 | W < V}
    by_cases hne : 𝒞'.Nonempty
    · let fr : Submodule ℂ E → ℕ := fun W => Module.finrank ℂ W
      have hfin_ne : (fr '' 𝒞').Nonempty := hne.image fr
      have hfin_bdd : BddAbove (fr '' 𝒞') := by
        refine ⟨d, ?_⟩
        rintro _ ⟨W, hW, rfl⟩
        exact (Submodule.finrank_mono hW.2.le).trans hVd.le
      let k : ℕ := sSup (fr '' 𝒞')
      have hk_mem : k ∈ fr '' 𝒞' := Nat.sSup_mem hfin_ne hfin_bdd
      obtain ⟨W₀, hW₀, hW₀_rank⟩ := hk_mem
      have hW₀_rk : Module.finrank ℂ W₀ = k := hW₀_rank
      have hkd : k < d := by
        rw [← hW₀_rk, ← hVd]
        exact Submodule.finrank_lt_finrank_of_lt hW₀.2
      have h𝒞'_le : ∀ W ∈ 𝒞', W ≤ W₀ := by
        intro W hW
        rcases hchain W hW.1 W₀ hW₀.1 with hle | hge
        · exact hle
        · have hle_k : Module.finrank ℂ W ≤ k :=
            le_csSup hfin_bdd ⟨W, hW, rfl⟩
          have heq : Module.finrank ℂ W₀ = Module.finrank ℂ W :=
            le_antisymm (Submodule.finrank_mono hge) (hW₀_rk.symm ▸ hle_k)
          exact (Submodule.eq_of_le_of_finrank_eq hge heq).symm.le
      obtain ⟨v₀, hv₀_li, hv₀_span, hv₀_chain⟩ :=
        ih k hkd W₀ hW₀_rk 𝒞' h𝒞'_le (fun W₁ h₁ W₂ h₂ => hchain W₁ h₁.1 W₂ h₂.1)
      let W₀_sub : Submodule ℂ V := W₀.comap V.subtype
      obtain ⟨C_sub, hC_compl⟩ := Submodule.exists_isCompl W₀_sub
      let C : Submodule ℂ E := C_sub.map V.subtype
      have hW₀_map : W₀_sub.map V.subtype = W₀ :=
        Submodule.map_comap_eq_self (by simpa using hW₀.2.le)
      have hdisj : Disjoint W₀ C := by
        rw [Submodule.disjoint_def]
        intro x hxW hxC
        rcases Submodule.mem_map.mp hxC with ⟨y, hyC, rfl⟩
        have hyW : y ∈ W₀_sub := hxW
        have hy0 : y = 0 := Submodule.disjoint_def.mp hC_compl.disjoint y hyW hyC
        simp [hy0]
      have hsup : W₀ ⊔ C = V := by
        rw [← hW₀_map, ← Submodule.map_sup, hC_compl.sup_eq_top]
        simp
      have hC_rank : Module.finrank ℂ C = d - k := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq W₀ C
        rw [hsup, hdisj.eq_bot, finrank_bot, add_zero, hVd, hW₀_rk] at hsum
        omega
      let bC : Module.Basis (Fin (d - k)) ℂ C := Module.finBasisOfFinrankEq ℂ C hC_rank
      let v : Fin d → E := fun i =>
        if h : i.1 < k then v₀ ⟨i.1, h⟩ else (bC ⟨i.1 - k, by omega⟩ : E)
      have hv_span_C : Submodule.span ℂ (Set.range (fun j : Fin (d - k) => (bC j : E))) = C := by
        have h1 : Set.range (fun j : Fin (d - k) => (bC j : E)) = C.subtype '' Set.range bC := by
          ext x; simp
        rw [h1, ← Submodule.map_span, bC.span_eq]
        simp
      have hv_span : Submodule.span ℂ (Set.range v) = V := by
        have hrange : Set.range v =
            Set.range v₀ ∪ Set.range (fun j : Fin (d - k) => (bC j : E)) := by
          ext x
          simp only [Set.mem_range, Set.mem_union]
          constructor
          · rintro ⟨i, rfl⟩
            by_cases hi : i.1 < k
            · left; exact ⟨⟨i.1, hi⟩, by simp [v, hi]⟩
            · right; exact ⟨⟨i.1 - k, by omega⟩, by simp [v, hi]⟩
          · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
            · exact ⟨⟨i.1, i.2.trans hkd⟩, by simp [v, i.2]⟩
            · exact ⟨⟨k + j.1, by omega⟩, by
                have hnot : ¬ (k + j.1 < k) := by omega
                simp [v, hnot]⟩
        rw [hrange, Submodule.span_union, hv₀_span, hv_span_C, hsup]
      have hv_li : LinearIndependent ℂ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsplit : ∑ i : Fin d, g i • v i =
            (∑ i : Fin k, g ⟨i.1, i.2.trans hkd⟩ • v₀ i) +
              (∑ j : Fin (d - k), g ⟨k + j.1, by omega⟩ • (bC j : E)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => i.1 < k)]
          congr 1
          · refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun i _ => ⟨⟨i.1, i.2.trans hkd⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩) (fun i hi => ?_)
            have hlt : i.1 < k := (Finset.mem_filter.mp hi).2
            simp [v, hlt]
          · refine Finset.sum_bij (fun i hi => ⟨i.1 - k, by
                have := (Finset.mem_filter.mp hi).2; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => by
                have ha' : ¬ a.1 < k := (Finset.mem_filter.mp ha).2
                have hb' : ¬ b.1 < k := (Finset.mem_filter.mp hb).2
                have hval : a.1 - k = b.1 - k := by simpa using congrArg Fin.val h
                exact Fin.ext (by omega))
              (fun j _ => ⟨⟨k + j.1, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
                Fin.ext (by simp)⟩)
              (fun i hi => by
                have hnot : ¬ i.1 < k := (Finset.mem_filter.mp hi).2
                have heq : (⟨k + (i.1 - k), by omega⟩ : Fin d) = i :=
                  Fin.ext (by dsimp; omega)
                simp [v, hnot, heq])
        rw [hsplit] at hg
        have h1_mem : ∑ i : Fin k, g ⟨i.1, i.2.trans hkd⟩ • v₀ i ∈ W₀ := by
          rw [← hv₀_span]
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have h2_mem : ∑ j : Fin (d - k), g ⟨k + j.1, by omega⟩ • (bC j : E) ∈ C :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bC j).2
        have h1_eq_neg : ∑ i : Fin k, g ⟨i.1, i.2.trans hkd⟩ • v₀ i =
            -(∑ j : Fin (d - k), g ⟨k + j.1, by omega⟩ • (bC j : E)) :=
          eq_neg_of_add_eq_zero_left hg
        have h1_zero : ∑ i : Fin k, g ⟨i.1, i.2.trans hkd⟩ • v₀ i = 0 := by
          have hmem : ∑ i : Fin k, g ⟨i.1, i.2.trans hkd⟩ • v₀ i ∈ W₀ ⊓ C :=
            ⟨h1_mem, h1_eq_neg ▸ C.neg_mem h2_mem⟩
          rw [hdisj.eq_bot] at hmem
          exact hmem
        have h2_zero : ∑ j : Fin (d - k), g ⟨k + j.1, by omega⟩ • (bC j : E) = 0 := by
          rw [h1_zero, zero_add] at hg; exact hg
        have hg1 : ∀ i : Fin k, g ⟨i.1, i.2.trans hkd⟩ = 0 :=
          Fintype.linearIndependent_iff.mp hv₀_li _ h1_zero
        have hg2 : ∀ j : Fin (d - k), g ⟨k + j.1, by omega⟩ = 0 := by
          have hbC_li : LinearIndependent ℂ (fun j : Fin (d - k) => (bC j : E)) :=
            bC.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
          exact Fintype.linearIndependent_iff.mp hbC_li _ h2_zero
        intro i
        by_cases hi : i.1 < k
        · exact hg1 ⟨i.1, hi⟩
        · have heq : (⟨k + (i.1 - k), by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
          simpa [heq] using hg2 ⟨i.1 - k, by omega⟩
      refine ⟨v, hv_li, hv_span, fun W hW => ?_⟩
      by_cases hWV : W = V
      · subst hWV
        have himg : v '' {i : Fin d | i.1 < Module.finrank ℂ W} = Set.range v := by
          rw [hVd]
          ext x
          simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
          exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩⟩
        rw [himg, hv_span]
      · have hW' : W ∈ 𝒞' := ⟨hW, lt_of_le_of_ne (h𝒞V W hW) hWV⟩
        have hWr : Module.finrank ℂ W ≤ k :=
          (Submodule.finrank_mono (h𝒞'_le W hW')).trans hW₀_rank.le
        have himg : v '' {i : Fin d | i.1 < Module.finrank ℂ W} =
            v₀ '' {i : Fin k | i.1 < Module.finrank ℂ W} := by
          ext x
          simp only [Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨i, hi, rfl⟩
            have hik : i.1 < k := hi.trans_le hWr
            exact ⟨⟨i.1, hik⟩, hi, by simp [v, hik]⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨⟨i.1, i.2.trans hkd⟩, hi, by simp [v, i.2]⟩
        rw [himg]
        exact hv₀_chain W hW'
    · let bV : Module.Basis (Fin d) ℂ V := Module.finBasisOfFinrankEq ℂ V hVd
      let v : Fin d → E := fun i => (bV i : E)
      have hv_li : LinearIndependent ℂ v :=
        bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
      have hv_span : Submodule.span ℂ (Set.range v) = V := by
        have h1 : Set.range v = V.subtype '' Set.range bV := by ext x; simp [v]
        rw [h1, ← Submodule.map_span, bV.span_eq]; simp
      refine ⟨v, hv_li, hv_span, fun W hW => ?_⟩
      have hWV : W = V := by
        by_contra hne_eq
        exact hne ⟨W, hW, lt_of_le_of_ne (h𝒞V W hW) hne_eq⟩
      subst hWV
      have himg : v '' {i : Fin d | i.1 < Module.finrank ℂ W} = Set.range v := by
        rw [hVd]
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
        exact ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩⟩
      rw [himg, hv_span]

/-- For any totally ordered chain `𝒞` of submodules of `Fin n → ℂ`, there exists a basis
`b : Module.Basis (Fin n) ℂ (Fin n → ℂ)` such that every `W ∈ 𝒞` equals the span of
`{b i | i.1 < finrank ℂ W}`. -/
theorem exists_basis_of_submodule_chain {n : ℕ}
    (𝒞 : Set (Submodule ℂ (Fin n → ℂ)))
    (hchain : ∀ W₁ ∈ 𝒞, ∀ W₂ ∈ 𝒞, W₁ ≤ W₂ ∨ W₂ ≤ W₁) :
    ∃ b : Module.Basis (Fin n) ℂ (Fin n → ℂ),
      ∀ W ∈ 𝒞, W = Submodule.span ℂ (b '' {i : Fin n | i.1 < Module.finrank ℂ W}) := by
  have htop : Module.finrank ℂ (⊤ : Submodule ℂ (Fin n → ℂ)) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  obtain ⟨v, hv_li, hv_span, hv_chain⟩ :=
    exists_li_spanning_of_chain n (⊤ : Submodule ℂ (Fin n → ℂ)) htop 𝒞
      (fun _ _ => le_top) hchain
  refine ⟨Module.Basis.mk hv_li hv_span.ge, fun W hW => ?_⟩
  simpa [Module.Basis.coe_mk] using hv_chain W hW

/-! ### Theorem 5.1 (`thm:nullspaceDec`) -/

/-- For positive semidefinite matrices `A ≤ B`, `ker B ≤ ker A`. -/
theorem ker_le_ker_of_posSemidef_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hle : A ≤ B) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
  rw [← hA.dotProduct_mulVec_zero_iff]
  have hre_le : (star x ⬝ᵥ A *ᵥ x).re ≤ (star x ⬝ᵥ B *ᵥ x).re :=
    (isHermitian_le_iff_re_dotProduct hA.isHermitian hB.isHermitian).mp hle x
  have hB0 : star x ⬝ᵥ B *ᵥ x = 0 := by rw [hx, dotProduct_zero]
  have hre_nn : 0 ≤ (star x ⬝ᵥ A *ᵥ x).re := hA.re_dotProduct_nonneg x
  have hre0 : (star x ⬝ᵥ A *ᵥ x).re = 0 := by
    rw [hB0, Complex.zero_re] at hre_le
    linarith
  have him0 : (star x ⬝ᵥ A *ᵥ x).im = 0 := by
    have hnn := hA.dotProduct_mulVec_nonneg x
    exact (RCLike.nonneg_iff.mp hnn).2
  exact Complex.ext hre0 him0

/-- Rank-nullity identity for square complex matrices: `A.rank + finrank (ker A) = n`. -/
theorem rank_add_finrank_ker {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) = n := by
  have hrange : A.rank = Module.finrank ℂ (LinearMap.range A.mulVecLin) := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.range_mulVecLin]
  rw [hrange, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

/-- If `ker A ≤ ker B`, then `B.rank ≤ A.rank`. -/
private theorem rank_le_of_ker_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin) :
    B.rank ≤ A.rank := by
  have h1 := rank_add_finrank_ker A
  have h2 := rank_add_finrank_ker B
  have h3 := Submodule.finrank_mono h
  omega

/-- Weakly decreasing matrix functions satisfy `Q t_pos ≤ Q_plus ≤ Q t₀ ≤ Q_minus ≤ Q t_neg`
for `t_neg < t₀ < t_pos`. -/
private theorem nullspaceDec_loewner_chain {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef) (hQ_dec : IsWeaklyDecreasing T Q)
    {t_neg t₀ t_pos : ℝ} (ht_neg : t_neg ∈ T) (ht₀ : t₀ ∈ T) (ht_pos : t_pos ∈ T)
    (hlt₁ : t_neg < t₀) (hlt₂ : t₀ < t_pos)
    {Q_minus Q_plus : Matrix (Fin n) (Fin n) ℂ}
    (hminus : Tendsto Q (𝓝[<] t₀) (𝓝 Q_minus))
    (hplus : Tendsto Q (𝓝[>] t₀) (𝓝 Q_plus)) :
    Q t_pos ≤ Q_plus ∧ Q_plus ≤ Q t₀ ∧ Q t₀ ≤ Q_minus ∧ Q_minus ≤ Q t_neg := by
  have hQ_H : ∀ t ∈ T, (Q t).IsHermitian := fun t ht => (hQ_psd t ht).isHermitian
  have hQ_auc : IsMatrixAUCLoc T Q :=
    ((weaklyDecreasing_iff_auc_and_deriv_nonpos hT hQ_H).mp hQ_dec).1
  have hjumps := auc_jumps hT hQ_auc ht₀ hminus hplus
  have hdec := (isWeaklyDecreasing_iff.mp hQ_dec).2
  have hminus_le : Q_minus ≤ Q t_neg := by
    rw [Matrix.le_iff]
    have htend : Tendsto (fun t => Q t_neg - Q t) (𝓝[<] t₀) (𝓝 (Q t_neg - Q_minus)) :=
      tendsto_const_nhds.sub hminus
    have hmem : ∀ᶠ t in 𝓝[<] t₀, (Q t_neg - Q t).PosSemidef := by
      filter_upwards [Ioo_mem_nhdsLT hlt₁] with t ht
      have htT : t ∈ T := hT.Icc_subset ht_neg ht₀ ⟨ht.1.le, ht.2.le⟩
      exact Matrix.le_iff.mp (hdec ht_neg htT ht.1.le)
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto htend hmem
  have hpos_le : Q t_pos ≤ Q_plus := by
    rw [Matrix.le_iff]
    have htend : Tendsto (fun t => Q t - Q t_pos) (𝓝[>] t₀) (𝓝 (Q_plus - Q t_pos)) :=
      hplus.sub tendsto_const_nhds
    have hmem : ∀ᶠ t in 𝓝[>] t₀, (Q t - Q t_pos).PosSemidef := by
      filter_upwards [Ioo_mem_nhdsGT hlt₂] with t ht
      have htT : t ∈ T := hT.Icc_subset ht₀ ht_pos ⟨ht.1.le, ht.2.le⟩
      exact Matrix.le_iff.mp (hdec htT ht_pos ht.2.le)
    exact isClosed_setOfPred_posSemidef.mem_of_tendsto htend hmem
  exact ⟨hpos_le, hjumps.2.2.1, hjumps.2.2.2, hminus_le⟩

/-- Theorem 5.1(1) (`thm:nullspaceDec`, `it:nullspaceDec:1`): For a weakly decreasing positive
semidefinite matrix function `Q` on an open interval `T`, the kernels form an increasing chain
`ker Q(t_neg) ≤ ker Q(t₀⁻) ≤ ker Q(t₀) ≤ ker Q(t₀⁺) ≤ ker Q(t_pos)` whenever
`t_neg < t₀ < t_pos` in `T`. -/
theorem nullspaceDec_ker_chain {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef) (hQ_dec : IsWeaklyDecreasing T Q)
    {t_neg t₀ t_pos : ℝ} (ht_neg : t_neg ∈ T) (ht₀ : t₀ ∈ T) (ht_pos : t_pos ∈ T)
    (hlt₁ : t_neg < t₀) (hlt₂ : t₀ < t_pos)
    {Q_minus Q_plus : Matrix (Fin n) (Fin n) ℂ}
    (hminus : Tendsto Q (𝓝[<] t₀) (𝓝 Q_minus))
    (hplus : Tendsto Q (𝓝[>] t₀) (𝓝 Q_plus)) :
    LinearMap.ker (Q t_neg).mulVecLin ≤ LinearMap.ker Q_minus.mulVecLin ∧
      LinearMap.ker Q_minus.mulVecLin ≤ LinearMap.ker (Q t₀).mulVecLin ∧
      LinearMap.ker (Q t₀).mulVecLin ≤ LinearMap.ker Q_plus.mulVecLin ∧
      LinearMap.ker Q_plus.mulVecLin ≤ LinearMap.ker (Q t_pos).mulVecLin := by
  have hloew := nullspaceDec_loewner_chain hT hQ_psd hQ_dec ht_neg ht₀ ht_pos hlt₁ hlt₂ hminus hplus
  have hm_psd := auc_leftLim_posSemidef hT hQ_psd ht₀ hminus
  have hp_psd := auc_rightLim_posSemidef hT hQ_psd ht₀ hplus
  exact ⟨ker_le_ker_of_posSemidef_le hm_psd (hQ_psd t_neg ht_neg) hloew.2.2.2,
    ker_le_ker_of_posSemidef_le (hQ_psd t₀ ht₀) hm_psd hloew.2.2.1,
    ker_le_ker_of_posSemidef_le hp_psd (hQ_psd t₀ ht₀) hloew.2.1,
    ker_le_ker_of_posSemidef_le (hQ_psd t_pos ht_pos) hp_psd hloew.1⟩

/-- Counterexample to the literal statement of Theorem 5.1(2) (`it:nullspaceDec:2`):
The source literally writes `t_{-1} ≤ t₀ ≤ t₁` instead of `t_{-1} < t₀ < t₁`. On the genuine
weakly decreasing positive semidefinite function `Q(t) = 1` for `t < 0` and `0` for `t ≥ 0`
over `T = univ`, at `t_{-1} = t₀ = t₁ = 0` we have `lim_{t → 0⁻} Q(t) = 1` of rank `1`, while
`Q(0) = 0` has rank `0`, refuting `rank(Q(t_{-1})) ≥ rank(lim_{t → t₀⁻} Q(t))`. -/
theorem nullspaceDec_rank_chain_literal_counterexample :
    let Q : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun t => if t < 0 then 1 else 0
    IsOpenInterval (univ : Set ℝ) ∧
      (∀ t ∈ (univ : Set ℝ), (Q t).PosSemidef) ∧
      IsWeaklyDecreasing univ Q ∧
      IsMatrixAUCLoc univ Q ∧
      Tendsto Q (𝓝[<] (0 : ℝ)) (𝓝 1) ∧
      Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (0 : ℝ) ≤ 0 ∧
      ¬ ((1 : Matrix (Fin 1) (Fin 1) ℂ).rank ≤ (Q 0).rank) := by
  intro Q
  have hpsd : ∀ t ∈ (univ : Set ℝ), (Q t).PosSemidef := fun t _ => by
    dsimp only [Q]
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  have hdec : IsWeaklyDecreasing univ Q := by
    rw [isWeaklyDecreasing_iff]
    refine ⟨fun t ht => (hpsd t ht).isHermitian, fun s _ t _ hst => ?_⟩
    dsimp only [Q]
    split_ifs with ht hs
    · exact le_rfl
    · exfalso; linarith
    · rw [Matrix.le_iff, sub_zero]; exact Matrix.PosSemidef.one
    · exact le_rfl
  have hauc : IsMatrixAUCLoc univ Q :=
    ((weaklyDecreasing_iff_auc_and_deriv_nonpos isOpenInterval_univ
      (fun t ht => (hpsd t ht).isHermitian)).mp hdec).1
  have hminus : Tendsto Q (𝓝[<] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Q, show t < 0 from ht]
  have hplus : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hnot : ¬ t < 0 := not_lt.mpr (le_of_lt ht)
    simp [Q, hnot]
  have hnot_le : ¬ ((1 : Matrix (Fin 1) (Fin 1) ℂ).rank ≤ (Q 0).rank) := by
    have hQ0 : Q 0 = 0 := by simp [Q]
    rw [hQ0, Matrix.rank_one, Matrix.rank_zero, Fintype.card_fin]
    omega
  exact ⟨isOpenInterval_univ, hpsd, hdec, hauc, hminus, hplus, le_rfl, hnot_le⟩

/-- Counterexample to the literal statement of Theorem 5.1(3) (`it:nullspaceDec:3`):
The source claims `lim_{s → t⁻} Q̃(s)` has a positive definite leading block of size
`r_-(t) := lim_{s → t⁻} rank(Q(s))`. On the genuine continuous (`W^{1,1}_loc`) weakly decreasing
positive semidefinite function `Q(t) = max(-t, 0) • I₁` over `T = univ`, `r_-(0) = 1` whereas
`lim_{s → 0⁻} Q(s) = 0` has rank `0`, so no invertible `V` can make the `1 × 1` leading block of
`lim_{s → 0⁻} (Vᴴ Q(s) V)` positive definite. -/
theorem nullspaceDec_leftLim_rank_literal_counterexample :
    let Q : ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
      fun t => if t < 0 then (((-t : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) else 0
    IsOpenInterval (univ : Set ℝ) ∧
      (∀ t ∈ (univ : Set ℝ), (Q t).PosSemidef) ∧
      IsWeaklyDecreasing univ Q ∧
      IsMatrixAUCLoc univ Q ∧
      Tendsto (fun s => (Q s).rank) (𝓝[<] (0 : ℝ)) (𝓝 1) ∧
      Tendsto Q (𝓝[<] (0 : ℝ)) (𝓝 0) ∧
      ∀ V : Matrix (Fin 1) (Fin 1) ℂ, IsUnit V →
        ¬ HasNullSpaceBlockForm (Vᴴ * (0 : Matrix (Fin 1) (Fin 1) ℂ) * V) 1 le_rfl := by
  intro Q
  have hnn_ofReal : ∀ {r : ℝ}, 0 ≤ r → (0 : ℂ) ≤ (r : ℂ) := fun hr => by
    rw [RCLike.nonneg_iff]; simp [hr]
  have hpsd : ∀ t ∈ (univ : Set ℝ), (Q t).PosSemidef := fun t _ => by
    dsimp only [Q]
    split_ifs with ht
    · exact Matrix.PosSemidef.one.smul (hnn_ofReal (by linarith))
    · exact Matrix.PosSemidef.zero
  have hdec : IsWeaklyDecreasing univ Q := by
    rw [isWeaklyDecreasing_iff]
    refine ⟨fun t ht => (hpsd t ht).isHermitian, fun s _ t _ hst => ?_⟩
    dsimp only [Q]
    split_ifs with ht hs
    · rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
      exact Matrix.PosSemidef.one.smul (hnn_ofReal (by linarith))
    · exfalso; linarith
    · rw [Matrix.le_iff, sub_zero]
      exact Matrix.PosSemidef.one.smul (hnn_ofReal (by linarith))
    · exact le_rfl
  have hauc : IsMatrixAUCLoc univ Q :=
    ((weaklyDecreasing_iff_auc_and_deriv_nonpos isOpenInterval_univ
      (fun t ht => (hpsd t ht).isHermitian)).mp hdec).1
  have hrank_lt : Tendsto (fun s => (Q s).rank) (𝓝[<] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs_lt : s < 0 := hs
    simp only [Q, hs_lt, ↓reduceIte]
    have hne : ((-s : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show -s ≠ 0 by linarith)
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hne),
      Matrix.rank_one, Fintype.card_fin]
  have hQ_lim : Tendsto Q (𝓝[<] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => (((-t : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) :=
      (Complex.continuous_ofReal.comp continuous_neg).smul continuous_const
    have h0 : Tendsto (fun t : ℝ => (((-t : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))
        (𝓝[<] (0 : ℝ)) (𝓝 0) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Q, show t < 0 from ht]
  have hno_blk : ∀ V : Matrix (Fin 1) (Fin 1) ℂ, IsUnit V →
      ¬ HasNullSpaceBlockForm (Vᴴ * (0 : Matrix (Fin 1) (Fin 1) ℂ) * V) 1 le_rfl := by
    intro V _ hblk
    have hr := hblk.rank_eq
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.rank_zero] at hr
    omega
  exact ⟨isOpenInterval_univ, hpsd, hdec, hauc, hrank_lt, hQ_lim, hno_blk⟩

/-- Theorem 5.1(2) repaired (`thm:nullspaceDec`, `it:nullspaceDec:2`): For `t_neg < t₀ < t_pos`
in `T`, the ranks satisfy
`rank(Q(t_pos)) ≤ rank(Q(t₀⁺)) ≤ rank(Q(t₀)) ≤ rank(Q(t₀⁻)) ≤ rank(Q(t_neg))`. -/
theorem nullspaceDec_rank_chain {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef) (hQ_dec : IsWeaklyDecreasing T Q)
    {t_neg t₀ t_pos : ℝ} (ht_neg : t_neg ∈ T) (ht₀ : t₀ ∈ T) (ht_pos : t_pos ∈ T)
    (hlt₁ : t_neg < t₀) (hlt₂ : t₀ < t_pos)
    {Q_minus Q_plus : Matrix (Fin n) (Fin n) ℂ}
    (hminus : Tendsto Q (𝓝[<] t₀) (𝓝 Q_minus))
    (hplus : Tendsto Q (𝓝[>] t₀) (𝓝 Q_plus)) :
    (Q t_pos).rank ≤ Q_plus.rank ∧
      Q_plus.rank ≤ (Q t₀).rank ∧
      (Q t₀).rank ≤ Q_minus.rank ∧
      Q_minus.rank ≤ (Q t_neg).rank := by
  have hk := nullspaceDec_ker_chain hT hQ_psd hQ_dec ht_neg ht₀ ht_pos hlt₁ hlt₂ hminus hplus
  exact ⟨rank_le_of_ker_le hk.2.2.2, rank_le_of_ker_le hk.2.2.1,
    rank_le_of_ker_le hk.2.1, rank_le_of_ker_le hk.1⟩

/-- Theorem 5.1(2) monotonicity: `t ↦ rank(Q(t))` is antitone on `T`. -/
theorem nullspaceDec_rank_antitone {n : ℕ} {T : Set ℝ}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef) (hQ_dec : IsWeaklyDecreasing T Q) :
    AntitoneOn (fun t => (Q t).rank) T := by
  intro s hs t ht hst
  have hle : Q t ≤ Q s := (isWeaklyDecreasing_iff.mp hQ_dec).2 hs ht hst
  exact rank_le_of_ker_le (ker_le_ker_of_posSemidef_le (hQ_psd t ht) (hQ_psd s hs) hle)

/-- Helper: on a right neighborhood `(t₀, s₁)`, `ker (Q s)` is constant and equals `ker Q_plus`. -/
theorem nullspaceDec_ker_eventually_right {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef) (hQ_dec : IsWeaklyDecreasing T Q)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {Q_plus : Matrix (Fin n) (Fin n) ℂ}
    (hplus : Tendsto Q (𝓝[>] t₀) (𝓝 Q_plus)) :
    ∀ᶠ s in 𝓝[>] t₀, LinearMap.ker (Q s).mulVecLin = LinearMap.ker Q_plus.mulVecLin := by
  have hanti := nullspaceDec_rank_antitone hQ_psd hQ_dec
  obtain ⟨b, hbT, htb⟩ := hT.exists_gt_mem ht₀
  let S : Set ℕ := {r | ∃ s ∈ T, t₀ < s ∧ (Q s).rank = r}
  have hS_ne : S.Nonempty := ⟨(Q b).rank, b, hbT, htb, rfl⟩
  have hS_bdd : BddAbove S := ⟨n, by rintro _ ⟨s, _, _, rfl⟩; exact Matrix.rank_le_height (Q s)⟩
  let r_max : ℕ := sSup S
  obtain ⟨s₁, hs₁T, hts₁, hs₁_rank⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hconst_rank : ∀ s ∈ Ioo t₀ s₁, (Q s).rank = r_max := by
    intro s hs
    have hsT : s ∈ T := hT.Icc_subset ht₀ hs₁T ⟨hs.1.le, hs.2.le⟩
    have hge : r_max ≤ (Q s).rank := by
      have h1 : (Q s₁).rank ≤ (Q s).rank := hanti hsT hs₁T hs.2.le
      rw [hs₁_rank] at h1
      exact h1
    exact le_antisymm (le_csSup hS_bdd ⟨s, hsT, hs.1, rfl⟩) hge
  have hconst_ker : ∀ s ∈ Ioo t₀ s₁, ∀ s' ∈ Ioo t₀ s₁,
      LinearMap.ker (Q s).mulVecLin = LinearMap.ker (Q s').mulVecLin := by
    intro s hs s' hs'
    have haux : ∀ a ∈ Ioo t₀ s₁, ∀ c ∈ Ioo t₀ s₁, a ≤ c →
        LinearMap.ker (Q a).mulVecLin = LinearMap.ker (Q c).mulVecLin := by
      intro a ha c hc hac
      have haT : a ∈ T := hT.Icc_subset ht₀ hs₁T ⟨ha.1.le, ha.2.le⟩
      have hcT : c ∈ T := hT.Icc_subset ht₀ hs₁T ⟨hc.1.le, hc.2.le⟩
      have hle : LinearMap.ker (Q a).mulVecLin ≤ LinearMap.ker (Q c).mulVecLin :=
        ker_le_ker_of_posSemidef_le (hQ_psd c hcT) (hQ_psd a haT)
          ((isWeaklyDecreasing_iff.mp hQ_dec).2 haT hcT hac)
      have hfr : Module.finrank ℂ (LinearMap.ker (Q a).mulVecLin) =
          Module.finrank ℂ (LinearMap.ker (Q c).mulVecLin) := by
        have h1 := rank_add_finrank_ker (Q a)
        have h2 := rank_add_finrank_ker (Q c)
        rw [hconst_rank a ha] at h1
        rw [hconst_rank c hc] at h2
        omega
      exact Submodule.eq_of_le_of_finrank_eq hle hfr
    rcases le_total s s' with h | h
    · exact haux s hs s' hs' h
    · exact (haux s' hs' s hs h).symm
  filter_upwards [Ioo_mem_nhdsGT hts₁] with s hs
  have hsT : s ∈ T := hT.Icc_subset ht₀ hs₁T ⟨hs.1.le, hs.2.le⟩
  obtain ⟨a, haT, hat₀⟩ := hT.exists_lt_mem ht₀
  have hQ_auc : IsMatrixAUCLoc T Q :=
    ((weaklyDecreasing_iff_auc_and_deriv_nonpos hT
      (fun t ht => (hQ_psd t ht).isHermitian)).mp hQ_dec).1
  obtain ⟨Q_minus, _, hminus, _⟩ := auc_exists_leftLim_rightLim hT hQ_auc ht₀
  have hker_le := (nullspaceDec_ker_chain hT hQ_psd hQ_dec haT ht₀ hsT hat₀ hs.1 hminus hplus).2.2.2
  refine le_antisymm ?_ hker_le
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have heval : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => A *ᵥ x) := by
    let φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun A => A *ᵥ x
        map_add' := fun A B => Matrix.add_mulVec A B x
        map_smul' := fun c A => Matrix.smul_mulVec c A x }
    exact φ.continuous_of_finiteDimensional
  have htend : Tendsto (fun t => Q t *ᵥ x) (𝓝[>] t₀) (𝓝 (Q_plus *ᵥ x)) :=
    (heval.tendsto Q_plus).comp hplus
  have hzero : (fun t => Q t *ᵥ x) =ᶠ[𝓝[>] t₀] 0 := by
    filter_upwards [Ioo_mem_nhdsGT hts₁] with t ht
    have htx : x ∈ LinearMap.ker (Q t).mulVecLin := hconst_ker s hs t ht ▸ hx
    exact LinearMap.mem_ker.mp htx
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hzero.symm)

/-- Theorem 5.1(2)–(3) right rank limit: `rank(Q(s)) → rank(Q(t₀⁺))` as `s → t₀⁺`. -/
theorem nullspaceDec_rank_tendsto_right {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef) (hQ_dec : IsWeaklyDecreasing T Q)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {Q_plus : Matrix (Fin n) (Fin n) ℂ}
    (hplus : Tendsto Q (𝓝[>] t₀) (𝓝 Q_plus)) :
    Tendsto (fun s => (Q s).rank) (𝓝[>] t₀) (𝓝 Q_plus.rank) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nullspaceDec_ker_eventually_right hT hQ_psd hQ_dec ht₀ hplus] with s hs
  have h1 := rank_add_finrank_ker (Q s)
  have h2 := rank_add_finrank_ker Q_plus
  rw [hs] at h1
  omega

/-- Theorem 5.1(2)–(3) repaired left rank limit: `rank(Q(s))` converges as `s → t₀⁻` to an integer
`r_minus` satisfying `rank(Q(t₀⁻)) ≤ r_minus` (strict inequality is possible, as shown by
`nullspaceDec_leftLim_rank_literal_counterexample`). -/
theorem nullspaceDec_rank_tendsto_left {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef) (hQ_dec : IsWeaklyDecreasing T Q)
    {t₀ : ℝ} (ht₀ : t₀ ∈ T) {Q_minus : Matrix (Fin n) (Fin n) ℂ}
    (hminus : Tendsto Q (𝓝[<] t₀) (𝓝 Q_minus)) :
    ∃ r_minus : ℕ, Tendsto (fun s => (Q s).rank) (𝓝[<] t₀) (𝓝 r_minus) ∧
      Q_minus.rank ≤ r_minus := by
  have hanti := nullspaceDec_rank_antitone hQ_psd hQ_dec
  obtain ⟨a, haT, hat₀⟩ := hT.exists_lt_mem ht₀
  let S : Set ℕ := {r | ∃ s ∈ T, s < t₀ ∧ (Q s).rank = r}
  have hS_ne : S.Nonempty := ⟨(Q a).rank, a, haT, hat₀, rfl⟩
  let r_min : ℕ := sInf S
  obtain ⟨s₁, hs₁T, hs₁t, hs₁_rank⟩ := Nat.sInf_mem hS_ne
  refine ⟨r_min, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs₁t] with s hs
    have hsT : s ∈ T := hT.Icc_subset hs₁T ht₀ ⟨hs.1.le, hs.2.le⟩
    have hle1 : (Q s).rank ≤ r_min := by
      have h1 : (Q s).rank ≤ (Q s₁).rank := hanti hs₁T hsT hs.1.le
      rw [hs₁_rank] at h1
      exact h1
    have hle2 : r_min ≤ (Q s).rank := Nat.sInf_le (show (Q s).rank ∈ S from ⟨s, hsT, hs.2, rfl⟩)
    exact (le_antisymm hle1 hle2).symm
  · obtain ⟨b, hbT, htb⟩ := hT.exists_gt_mem ht₀
    have hQ_auc : IsMatrixAUCLoc T Q :=
      ((weaklyDecreasing_iff_auc_and_deriv_nonpos hT
        (fun t ht => (hQ_psd t ht).isHermitian)).mp hQ_dec).1
    obtain ⟨_, Q_plus, _, hplus⟩ := auc_exists_leftLim_rightLim hT hQ_auc ht₀
    have hrc := nullspaceDec_rank_chain hT hQ_psd hQ_dec hs₁T ht₀ hbT hs₁t htb hminus hplus
    omega

/-- The collection of all kernels `{ker Q(t), ker Q(t⁻), ker Q(t⁺) | t ∈ T}` is totally ordered
by inclusion. -/
theorem nullspaceDec_ker_family_chain {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef) (hQ_dec : IsWeaklyDecreasing T Q) :
    let 𝒞 : Set (Submodule ℂ (Fin n → ℂ)) :=
      {W | ∃ t ∈ T, W = LinearMap.ker (Q t).mulVecLin ∨
        (∃ M, Tendsto Q (𝓝[<] t) (𝓝 M) ∧ W = LinearMap.ker M.mulVecLin) ∨
        (∃ M, Tendsto Q (𝓝[>] t) (𝓝 M) ∧ W = LinearMap.ker M.mulVecLin)}
    ∀ W₁ ∈ 𝒞, ∀ W₂ ∈ 𝒞, W₁ ≤ W₂ ∨ W₂ ≤ W₁ := by
  intro 𝒞 W₁ hW₁ W₂ hW₂
  have hQ_auc : IsMatrixAUCLoc T Q :=
    ((weaklyDecreasing_iff_auc_and_deriv_nonpos hT
      (fun t ht => (hQ_psd t ht).isHermitian)).mp hQ_dec).1
  have hpoint : ∀ t ∈ T, ∀ W,
      (W = LinearMap.ker (Q t).mulVecLin ∨
        (∃ M, Tendsto Q (𝓝[<] t) (𝓝 M) ∧ W = LinearMap.ker M.mulVecLin) ∨
        (∃ M, Tendsto Q (𝓝[>] t) (𝓝 M) ∧ W = LinearMap.ker M.mulVecLin)) →
      ∀ M_m M_p, Tendsto Q (𝓝[<] t) (𝓝 M_m) → Tendsto Q (𝓝[>] t) (𝓝 M_p) →
      LinearMap.ker M_m.mulVecLin ≤ W ∧ W ≤ LinearMap.ker M_p.mulVecLin := by
    intro t ht W hW M_m M_p hm hp
    obtain ⟨a, haT, hat⟩ := hT.exists_lt_mem ht
    obtain ⟨b, hbT, htb⟩ := hT.exists_gt_mem ht
    have hk := nullspaceDec_ker_chain hT hQ_psd hQ_dec haT ht hbT hat htb hm hp
    rcases hW with rfl | ⟨M, hM, rfl⟩ | ⟨M, hM, rfl⟩
    · exact ⟨hk.2.1, hk.2.2.1⟩
    · rw [tendsto_nhds_unique hM hm]; exact ⟨le_rfl, hk.2.1.trans hk.2.2.1⟩
    · rw [tendsto_nhds_unique hM hp]; exact ⟨hk.2.1.trans hk.2.2.1, le_rfl⟩
  have hlt_le : ∀ {s t : ℝ}, s ∈ T → t ∈ T → s < t →
      ∀ Ws Wt,
      (Ws = LinearMap.ker (Q s).mulVecLin ∨
        (∃ M, Tendsto Q (𝓝[<] s) (𝓝 M) ∧ Ws = LinearMap.ker M.mulVecLin) ∨
        (∃ M, Tendsto Q (𝓝[>] s) (𝓝 M) ∧ Ws = LinearMap.ker M.mulVecLin)) →
      (Wt = LinearMap.ker (Q t).mulVecLin ∨
        (∃ M, Tendsto Q (𝓝[<] t) (𝓝 M) ∧ Wt = LinearMap.ker M.mulVecLin) ∨
        (∃ M, Tendsto Q (𝓝[>] t) (𝓝 M) ∧ Wt = LinearMap.ker M.mulVecLin)) →
      Ws ≤ Wt := by
    intro s t hs ht hst Ws Wt hWs hWt
    let m : ℝ := (s + t) / 2
    have hsm : s < m := by dsimp [m]; linarith
    have hmt : m < t := by dsimp [m]; linarith
    have hmT : m ∈ T := hT.Icc_subset hs ht ⟨hsm.le, hmt.le⟩
    obtain ⟨sm, sp, hsm_t, hsp_t⟩ := auc_exists_leftLim_rightLim hT hQ_auc hs
    obtain ⟨tm, tp, htm_t, htp_t⟩ := auc_exists_leftLim_rightLim hT hQ_auc ht
    obtain ⟨a, haT, has⟩ := hT.exists_lt_mem hs
    obtain ⟨b, hbT, htb⟩ := hT.exists_gt_mem ht
    have h1 := (hpoint s hs Ws hWs sm sp hsm_t hsp_t).2
    have h2 := (nullspaceDec_ker_chain hT hQ_psd hQ_dec haT hs hmT has hsm hsm_t hsp_t).2.2.2
    have h3 := (nullspaceDec_ker_chain hT hQ_psd hQ_dec hmT ht hbT hmt htb htm_t htp_t).1
    have h4 := (hpoint t ht Wt hWt tm tp htm_t htp_t).1
    exact h1.trans (h2.trans (h3.trans h4))
  rcases hW₁ with ⟨s, hs, hWs⟩
  rcases hW₂ with ⟨t, ht, hWt⟩
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact Or.inl (hlt_le hs ht hst W₁ W₂ hWs hWt)
  · obtain ⟨Mm, Mp, hm, hp⟩ := auc_exists_leftLim_rightLim hT hQ_auc hs
    obtain ⟨a, haT, has⟩ := hT.exists_lt_mem hs
    obtain ⟨b, hbT, hsb⟩ := hT.exists_gt_mem hs
    have hk := nullspaceDec_ker_chain hT hQ_psd hQ_dec haT hs hbT has hsb hm hp
    rcases hWs with rfl | ⟨M₁, hM₁, rfl⟩ | ⟨M₁, hM₁, rfl⟩ <;>
      rcases hWt with rfl | ⟨M₂, hM₂, rfl⟩ | ⟨M₂, hM₂, rfl⟩
    · exact Or.inl le_rfl
    · rw [tendsto_nhds_unique hM₂ hm]; exact Or.inr hk.2.1
    · rw [tendsto_nhds_unique hM₂ hp]; exact Or.inl hk.2.2.1
    · rw [tendsto_nhds_unique hM₁ hm]; exact Or.inl hk.2.1
    · rw [tendsto_nhds_unique hM₁ hm, tendsto_nhds_unique hM₂ hm]; exact Or.inl le_rfl
    · rw [tendsto_nhds_unique hM₁ hm, tendsto_nhds_unique hM₂ hp]
      exact Or.inl (hk.2.1.trans hk.2.2.1)
    · rw [tendsto_nhds_unique hM₁ hp]; exact Or.inr hk.2.2.1
    · rw [tendsto_nhds_unique hM₁ hp, tendsto_nhds_unique hM₂ hm]
      exact Or.inr (hk.2.1.trans hk.2.2.1)
    · rw [tendsto_nhds_unique hM₁ hp, tendsto_nhds_unique hM₂ hp]; exact Or.inl le_rfl
  · exact Or.inr (hlt_le ht hs hts W₂ W₁ hWt hWs)

/-- Helper: given a basis `b`, the matrix with reversed columns `[b (n-1), ..., b 0]` is
invertible. -/
private theorem isUnit_of_reversed_basis {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) :
    IsUnit (Matrix.of (fun r j : Fin n => b (Fin.rev j) r)) := by
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun r j => b (Fin.rev j) r)
  have hli : LinearIndependent ℂ V.col := by
    have : V.col = b ∘ Fin.rev := funext fun _ => rfl
    rw [this]
    exact b.linearIndependent.comp Fin.rev Fin.rev_injective
  have hrank : V.rank = n := by
    simpa [Fintype.card_fin] using
      Matrix.vecMul_surjective_iff_rank_eq_card.mp hli.vecMul_surjective
  have hker0 : LinearMap.ker V.mulVecLin = ⊥ := by
    have hrk := rank_add_finrank_ker V
    rw [hrank] at hrk
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hinj : Function.Injective V.mulVec := by
    intro x y hxy
    have : x - y ∈ LinearMap.ker V.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hxy, sub_self]
    rw [hker0, Submodule.mem_bot] at this
    exact sub_eq_zero.mp this
  have hdet : V.det ≠ 0 := fun hd => by
    obtain ⟨x, hx0, hVx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    exact hx0 (hinj (by simpa using hVx))
  exact (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- Helper: given a basis `b` whose prefixes span `ker M` for PSD `M`, the matrix `V` with
reversed columns `[b (n-1), ..., b 0]` puts `Vᴴ * M * V` into `HasNullSpaceBlockForm` of rank
`M.rank`. -/
private theorem hasNullSpaceBlockForm_of_reversed_basis {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef)
    (hker : LinearMap.ker M.mulVecLin =
      Submodule.span ℂ (b '' {i : Fin n | i.1 < Module.finrank ℂ (LinearMap.ker M.mulVecLin)})) :
    let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun r j => b (Fin.rev j) r)
    HasNullSpaceBlockForm (Vᴴ * M * V) M.rank (Matrix.rank_le_height M) := by
  intro V
  have hV_unit : IsUnit V := isUnit_of_reversed_basis b
  have hV_H_unit : IsUnit Vᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det V).mp hV_unit).map (starRingEnd ℂ)
  have hpsd : (Vᴴ * M * V).PosSemidef := hM.conjTranspose_mul_mul_same V
  refine posSemidef_hasNullSpaceBlockForm_of_ker hpsd (fun x => ?_)
  have hker_iff : x ∈ LinearMap.ker (Vᴴ * M * V).mulVecLin ↔
      V *ᵥ x ∈ LinearMap.ker M.mulVecLin := by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      have h1 : Vᴴ *ᵥ (M *ᵥ (V *ᵥ x)) = 0 := by
        simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using h
      obtain ⟨u, hu⟩ := hV_H_unit
      have h2 := congrArg (fun v => (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ v) h1
      simpa [Matrix.mulVec_mulVec, ← hu] using h2
    · intro h
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [hker_iff, hker]
  have hVx : V *ᵥ x = ∑ i : Fin n, x (Fin.rev i) • b i := by
    have h1 : V *ᵥ x = ∑ j : Fin n, x j • b (Fin.rev j) := by
      ext r
      simp [Matrix.mulVec, dotProduct, V, mul_comm]
    rw [h1]
    have hcomp := Equiv.sum_comp Fin.revPerm (fun i => x (Fin.rev i) • b i)
    simpa [Fin.revPerm, Fin.rev_rev] using hcomp
  have hfr : Module.finrank ℂ (LinearMap.ker M.mulVecLin) = n - M.rank := by
    have := rank_add_finrank_ker M; omega
  rw [hVx, hfr]
  have hrepr : ∀ y : Fin n → ℂ,
      y ∈ Submodule.span ℂ (b '' {i : Fin n | i.1 < n - M.rank}) ↔
        ∀ i : Fin n, n - M.rank ≤ i.1 → b.repr y i = 0 := by
    intro y
    constructor
    · intro hy i hi
      refine Submodule.span_induction (p := fun z _ => b.repr z i = 0) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, hj, rfl⟩
        rw [b.repr_self]
        have hne : j ≠ i := fun h => by subst h; exact absurd hj (not_lt.mpr hi)
        simp [hne]
      · simp
      · intro a c _ _ ha hc; simp [ha, hc]
      · intro a c _ hc; simp [hc]
    · intro h0
      rw [← b.sum_repr y]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : i.1 < n - M.rank
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · rw [h0 i (Nat.le_of_not_lt hi), zero_smul]
        exact Submodule.zero_mem _
  rw [hrepr]
  have hrepr_sum : ∀ i : Fin n, b.repr (∑ k : Fin n, x (Fin.rev k) • b k) i = x (Fin.rev i) := by
    intro i
    simp [map_sum, map_smul, b.repr_self, Finsupp.single_apply]
  simp only [hrepr_sum]
  constructor
  · intro h i
    have hle : n - M.rank ≤ (Fin.rev (Fin.castLE (Matrix.rank_le_height M) i)).1 := by
      simp [Fin.rev, Fin.castLE]; omega
    simpa [Fin.rev_rev] using h (Fin.rev (Fin.castLE (Matrix.rank_le_height M) i)) hle
  · intro h i hi
    have hlt : (Fin.rev i).1 < M.rank := by simp [Fin.rev]; omega
    have heq : Fin.castLE (Matrix.rank_le_height M) ⟨(Fin.rev i).1, hlt⟩ = Fin.rev i :=
      Fin.ext rfl
    have hx0 := h ⟨(Fin.rev i).1, hlt⟩
    rwa [heq] at hx0

/-- Theorem 5.1(3) repaired (`thm:nullspaceDec`, `it:nullspaceDec:3`):
For a weakly decreasing positive semidefinite matrix function `Q` on an open interval `T`,
there exists a constant invertible matrix `V` such that `Qt := fun t => Vᴴ * Q t * V` is
weakly decreasing, positive semidefinite, in `AUC_loc`, and puts `Qt(t)` and both one-sided
limits `Qt(t⁻)` and `Qt(t⁺)` into `HasNullSpaceBlockForm` of their exact ranks, with
`rank(Q(s)) → rank(Qt(t⁺))` as `s → t⁺` and `rank(Q(s)) → r_minus ≥ rank(Qt(t⁻))` as `s → t⁻`. -/
theorem nullspaceDec_constant_congruence {n : ℕ} {T : Set ℝ} (hT : IsOpenInterval T)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ_psd : ∀ t ∈ T, (Q t).PosSemidef) (hQ_dec : IsWeaklyDecreasing T Q) :
    ∃ V : Matrix (Fin n) (Fin n) ℂ, IsUnit V ∧
      let Qt : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => Vᴴ * Q t * V
      IsMatrixAUCLoc T Qt ∧
        (∀ t ∈ T, (Qt t).PosSemidef) ∧
        IsWeaklyDecreasing T Qt ∧
        (∀ t ∈ T, HasNullSpaceBlockForm (Qt t) (Q t).rank (Matrix.rank_le_height (Q t))) ∧
        (∀ t ∈ T, ∀ Qt_minus Qt_plus : Matrix (Fin n) (Fin n) ℂ,
          Tendsto Qt (𝓝[<] t) (𝓝 Qt_minus) →
          Tendsto Qt (𝓝[>] t) (𝓝 Qt_plus) →
          HasNullSpaceBlockForm Qt_minus Qt_minus.rank (Matrix.rank_le_height Qt_minus) ∧
          HasNullSpaceBlockForm Qt_plus Qt_plus.rank (Matrix.rank_le_height Qt_plus) ∧
          (∃ r_minus : ℕ, Tendsto (fun s => (Q s).rank) (𝓝[<] t) (𝓝 r_minus) ∧
            Qt_minus.rank ≤ r_minus) ∧
          Tendsto (fun s => (Q s).rank) (𝓝[>] t) (𝓝 Qt_plus.rank)) := by
  let 𝒞 : Set (Submodule ℂ (Fin n → ℂ)) :=
    {W | ∃ t ∈ T, W = LinearMap.ker (Q t).mulVecLin ∨
      (∃ M, Tendsto Q (𝓝[<] t) (𝓝 M) ∧ W = LinearMap.ker M.mulVecLin) ∨
      (∃ M, Tendsto Q (𝓝[>] t) (𝓝 M) ∧ W = LinearMap.ker M.mulVecLin)}
  obtain ⟨b, hb⟩ :=
    exists_basis_of_submodule_chain 𝒞 (nullspaceDec_ker_family_chain hT hQ_psd hQ_dec)
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of (fun r j => b (Fin.rev j) r)
  have hV_unit : IsUnit V := isUnit_of_reversed_basis b
  let Qt : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => Vᴴ * Q t * V
  have hQ_auc : IsMatrixAUCLoc T Q :=
    ((weaklyDecreasing_iff_auc_and_deriv_nonpos hT
      (fun t ht => (hQ_psd t ht).isHermitian)).mp hQ_dec).1
  have hQt_psd : ∀ t ∈ T, (Qt t).PosSemidef := fun t ht =>
    (hQ_psd t ht).conjTranspose_mul_mul_same V
  have hQt_dec : IsWeaklyDecreasing T Qt := by
    rw [isWeaklyDecreasing_iff]
    refine ⟨fun t ht => (hQt_psd t ht).isHermitian, fun s hs t ht hst => ?_⟩
    have hle := Matrix.le_iff.mp ((isWeaklyDecreasing_iff.mp hQ_dec).2 hs ht hst)
    rw [Matrix.le_iff]
    convert hle.conjTranspose_mul_mul_same V using 1
    simp only [Qt, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hQt_auc : IsMatrixAUCLoc T Qt :=
    ((weaklyDecreasing_iff_auc_and_deriv_nonpos hT
      (fun t ht => (hQt_psd t ht).isHermitian)).mp hQt_dec).1
  have hQt_blk : ∀ t ∈ T, HasNullSpaceBlockForm (Qt t) (Q t).rank (Matrix.rank_le_height (Q t)) :=
    fun t ht => hasNullSpaceBlockForm_of_reversed_basis b (hQ_psd t ht)
      (hb _ ⟨t, ht, Or.inl rfl⟩)
  have hcong_cont : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => Vᴴ * A * V) :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨V, hV_unit, hQt_auc, hQt_psd, hQt_dec, hQt_blk, fun t ht Qt_minus Qt_plus hm hp => ?_⟩
  obtain ⟨Q_m, Q_p, hQm, hQp⟩ := auc_exists_leftLim_rightLim hT hQ_auc ht
  have hQm_eq : Qt_minus = Vᴴ * Q_m * V :=
    tendsto_nhds_unique hm ((hcong_cont.tendsto Q_m).comp hQm)
  have hQp_eq : Qt_plus = Vᴴ * Q_p * V :=
    tendsto_nhds_unique hp ((hcong_cont.tendsto Q_p).comp hQp)
  have hblk_m0 : HasNullSpaceBlockForm Qt_minus Q_m.rank (Matrix.rank_le_height Q_m) := by
    rw [hQm_eq]
    exact hasNullSpaceBlockForm_of_reversed_basis b
      (auc_leftLim_posSemidef hT hQ_psd ht hQm) (hb _ ⟨t, ht, Or.inr (Or.inl ⟨Q_m, hQm, rfl⟩)⟩)
  have hblk_p0 : HasNullSpaceBlockForm Qt_plus Q_p.rank (Matrix.rank_le_height Q_p) := by
    rw [hQp_eq]
    exact hasNullSpaceBlockForm_of_reversed_basis b
      (auc_rightLim_posSemidef hT hQ_psd ht hQp) (hb _ ⟨t, ht, Or.inr (Or.inr ⟨Q_p, hQp, rfl⟩)⟩)
  have hr_m : Qt_minus.rank = Q_m.rank := hblk_m0.rank_eq
  have hr_p : Qt_plus.rank = Q_p.rank := hblk_p0.rank_eq
  have hblk_m : HasNullSpaceBlockForm Qt_minus Qt_minus.rank (Matrix.rank_le_height Qt_minus) := by
    simpa [hr_m] using hblk_m0
  have hblk_p : HasNullSpaceBlockForm Qt_plus Qt_plus.rank (Matrix.rank_le_height Qt_plus) := by
    simpa [hr_p] using hblk_p0
  obtain ⟨r_min, hr_tend, hr_le⟩ := nullspaceDec_rank_tendsto_left hT hQ_psd hQ_dec ht hQm
  refine ⟨hblk_m, hblk_p, ⟨r_min, hr_tend, hr_m ▸ hr_le⟩, ?_⟩
  rw [hr_p]
  exact nullspaceDec_rank_tendsto_right hT hQ_psd hQ_dec ht hQp

end Papers.arxiv_2412_16347
