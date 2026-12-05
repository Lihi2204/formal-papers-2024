module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Cache-Aided MIMO Communications: DoF Analysis and Transmitter
   Optimization", arXiv:2407.15743 (v3), https://arxiv.org/abs/2407.15743. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15743.DoF
public import Papers.arxiv_2407_15743.GenericChannelZf
public import Papers.arxiv_2407_15743.SystemModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Linear Zero-Forcing Converse and Alignment Counterexample for Cache-Aided MIMO

This module formalizes the necessity direction (Theorem 1, `DoF.tex:222-236`)
of Section III of *Cache-Aided MIMO Communications: DoF Analysis and Transmitter Optimization*
(`arXiv:2407.15743v3`) under standard Lean axioms, together with:

1. **Pigeonhole bucket multiplicity bound**: `exists_packet_bucket_card_ge_ceil`.
2. **Linear-decodability rank bounds**: `beta_le_G_and_linearIndependent_w_of_rx`,
   `isUnit_rxCombiner_of_linearIndependent`, and `zf_and_linearIndependent_of_exact_decoding`.
3. **Repaired Theorem 1**: `thm_dof_converse` and `thm_dof_converse_of_exact_decoding`, showing
   `IsDoFFeasible L G t Ω β` from zero-forcing, linear decodability, and the equivalent
   interference-channel rank lower bound `min L ((Ω - t - 1) * β) ≤ finrank (range ...)`.
4. **Alignment-free generic-channel converse when `β = G`**: `thm_dof_converse_full_rx_generic`
   over an open, dense, almost-sure (under both `iidComplexGaussianChannelMeasure` and Lebesgue
   `volume`) set of MIMO channels.
5. **Alignment counterexample when `β < G`**: `thm_dof_converse_counterexample_alignment`,
   showing `¬ IsDoFFeasible 2 2 1 4 1` while every tuple of invertible `2 × 2` channels admits
   ZF nulling and exact unit-gain decoding via receive interference alignment.

## Main declarations

- `Papers.arxiv_2407_15743.exists_packet_bucket_card_ge_ceil`
- `Papers.arxiv_2407_15743.beta_le_G_and_linearIndependent_w_of_rx`
- `Papers.arxiv_2407_15743.isUnit_rxCombiner_of_linearIndependent`
- `Papers.arxiv_2407_15743.zf_and_linearIndependent_of_exact_decoding`
- `Papers.arxiv_2407_15743.thm_dof_converse`
- `Papers.arxiv_2407_15743.thm_dof_converse_of_exact_decoding`
- `Papers.arxiv_2407_15743.thm_dof_converse_full_rx_generic`
- `Papers.arxiv_2407_15743.thm_dof_converse_counterexample_alignment`

## Source correspondence

- `DoF.tex` (Theorem 1 `\label{Th:DoF}`, lines 222-236).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2407_15743

open Finset

/-! ### 1. Pigeonhole Multiplicity Bound -/

section Pigeonhole

/-- If `β ≥ 1` subpackets `(P, q) ∈ M` have packet indices `P ∈ userPacketIndices target t k`
with `#target = Ω ≥ t + 1`, then at least one bucket `P` receives at least
`Nat.ceil (β / Nat.choose (Ω - 1) t)` subpackets. -/
theorem exists_packet_bucket_card_ge_ceil {K Ω t β : ℕ} (hΩ : t + 1 ≤ Ω) (hβ : 1 ≤ β)
    {target : Finset (Fin K)} (htarget : #target = Ω) {k : Fin K} (hk : k ∈ target)
    (M : Finset (Finset (Fin K) × Fin β)) (hM_card : #M = β)
    (hM_mem : ∀ pq ∈ M, pq.1 ∈ userPacketIndices target t k) :
    ∃ P ∈ userPacketIndices target t k,
      Nat.ceil ((β : ℚ) / (Nat.choose (Ω - 1) t : ℚ)) ≤ #(M.filter fun pq ↦ pq.1 = P) := by
  classical
  set S : ℕ := Nat.choose (Ω - 1) t
  have hS_pos : 0 < S := Nat.choose_pos (by omega)
  have hS_card : #(userPacketIndices target t k) = S := card_userPacketIndices htarget hk
  set c : ℕ := Nat.ceil ((β : ℚ) / (S : ℚ))
  have hc_pos : 0 < c := by
    rw [Nat.ceil_pos]
    exact div_pos (by exact_mod_cast hβ) (by exact_mod_cast hS_pos)
  by_contra hnone
  push Not at hnone
  have hsum : ∑ P ∈ userPacketIndices target t k, #(M.filter fun pq ↦ pq.1 = P) = β := by
    have h := (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) hM_mem).symm
    rwa [hM_card] at h
  have hle : β ≤ S * (c - 1) := by
    calc β = ∑ P ∈ userPacketIndices target t k, #(M.filter fun pq ↦ pq.1 = P) := hsum.symm
      _ ≤ ∑ _P ∈ userPacketIndices target t k, (c - 1) :=
        Finset.sum_le_sum fun P hP ↦ Nat.le_pred_of_lt (hnone P hP)
      _ = S * (c - 1) := by rw [Finset.sum_const, hS_card, smul_eq_mul]
  have hltQ : ((c - 1 : ℕ) : ℚ) < (β : ℚ) / (S : ℚ) :=
    Nat.lt_ceil.mp (Nat.sub_lt hc_pos Nat.one_pos)
  have hSQ : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS_pos
  have hltN : (c - 1) * S < β := by
    exact_mod_cast (lt_div_iff₀ hSQ).mp hltQ
  nlinarith

end Pigeonhole

/-! ### 2. Linear-Decodability Rank Bounds -/

section RankBounds

/-- Linear independence of the post-combined effective channels `(U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, pq))`
over a `β`-element slot set `M k` implies `β ≤ G`, linear independence of the pre-combined
received vectors `H k *ᵥ w (k, pq)`, and linear independence of the beamformers `w (k, pq)`. -/
theorem beta_le_G_and_linearIndependent_w_of_rx {K L G β : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    (M : Fin K → Finset (Finset (Fin K) × Fin β))
    (w : Fin K × Finset (Fin K) × Fin β → Fin L → ℂ)
    {k : Fin K} (hM_card : #(M k) = β)
    (hli : LinearIndependent ℂ fun pq : {pq // pq ∈ M k} ↦
      (U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, pq.val))) :
    β ≤ G ∧
      (LinearIndependent ℂ fun pq : {pq // pq ∈ M k} ↦ H k *ᵥ w (k, pq.val)) ∧
      (LinearIndependent ℂ fun pq : {pq // pq ∈ M k} ↦ w (k, pq.val)) := by
  have hli_Hw : LinearIndependent ℂ fun pq : {pq // pq ∈ M k} ↦ H k *ᵥ w (k, pq.val) := by
    refine LinearIndependent.of_comp (Matrix.mulVecLin (U_rx k)ᴴ) ?_
    simpa [Function.comp_def, Matrix.mulVecLin_apply] using hli
  have hli_w : LinearIndependent ℂ fun pq : {pq // pq ∈ M k} ↦ w (k, pq.val) := by
    refine LinearIndependent.of_comp (Matrix.mulVecLin (H k)) ?_
    simpa [Function.comp_def, Matrix.mulVecLin_apply] using hli_Hw
  have hβG : β ≤ G := by
    have hcard := hli_Hw.fintype_card_le_finrank
    simpa [Fintype.card_coe, hM_card, Module.finrank_pi, Fintype.card_fin] using hcard
  exact ⟨hβG, hli_Hw, hli_w⟩

/-- When `β = G` and `#(M k) = G`, linear independence of the `G` post-combined vectors
`(U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, pq))` in `ℂ^G` forces the square receive combiner `U_rx k` to be
invertible (`IsUnit (U_rx k)`). -/
theorem isUnit_rxCombiner_of_linearIndependent {K L G : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U_rx : Fin K → Matrix (Fin G) (Fin G) ℂ)
    (M : Fin K → Finset (Finset (Fin K) × Fin G))
    (w : Fin K × Finset (Fin K) × Fin G → Fin L → ℂ)
    {k : Fin K} (hM_card : #(M k) = G)
    (hli : LinearIndependent ℂ fun pq : {pq // pq ∈ M k} ↦
      (U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, pq.val))) :
    IsUnit (U_rx k) := by
  let T : (Fin G → ℂ) →ₗ[ℂ] (Fin G → ℂ) := Matrix.mulVecLin (U_rx k)ᴴ
  have hsub : Submodule.span ℂ
      (Set.range fun pq : {pq // pq ∈ M k} ↦ T (H k *ᵥ w (k, pq.val))) ≤
      LinearMap.range T :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun pq ↦ ⟨H k *ᵥ w (k, pq.val), rfl⟩)
  have hspan_dim : G ≤ Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun pq : {pq // pq ∈ M k} ↦ (U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, pq.val)))) := by
    rw [finrank_span_eq_card hli, Fintype.card_coe, hM_card]
  have hrange_le : Module.finrank ℂ (LinearMap.range T) ≤ G := by
    simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (LinearMap.range T)
  have hrange_eq : Module.finrank ℂ (LinearMap.range T) = Module.finrank ℂ (Fin G → ℂ) := by
    have hle : G ≤ Module.finrank ℂ (LinearMap.range T) :=
      le_trans hspan_dim (Submodule.finrank_mono (by simpa [T, Matrix.mulVecLin_apply] using hsub))
    rw [Module.finrank_pi, Fintype.card_fin]
    exact le_antisymm hrange_le hle
  have htop : LinearMap.range T = ⊤ := Submodule.eq_top_of_finrank_eq hrange_eq
  have hsurj : Function.Surjective T := LinearMap.range_eq_top.mp htop
  have hinj : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj
  have hcol_li : LinearIndependent ℂ (U_rx k)ᴴ.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmul : (U_rx k)ᴴ *ᵥ c = 0 := by
      ext r; have hr := congrFun hc r
      simpa [Matrix.mulVec, dotProduct, Matrix.col, mul_comm] using hr
    have hTc : T c = T 0 := by
      rw [map_zero]; simpa [T, Matrix.mulVecLin_apply] using hmul
    exact congrFun (hinj hTc) i
  have hconj_unit : IsUnit (U_rx k)ᴴ := Matrix.linearIndependent_col_iff_isUnit.mp hcol_li
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet_conj : IsUnit (U_rx k)ᴴ.det := (Matrix.isUnit_iff_isUnit_det _).mp hconj_unit
  rw [Matrix.det_conjTranspose] at hdet_conj
  exact isUnit_iff_ne_zero.mpr (star_ne_zero.mp (isUnit_iff_ne_zero.mp hdet_conj))

/-- Exact unit-gain linear decoding after cached interference cancellation implies both
inter-user zero-forcing (`w (k', pq) ∈ ker (equivInterfChannelMap ...)`) and linear independence
of the effective intended-signal vectors `(U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, pq))`. -/
theorem zf_and_linearIndependent_of_exact_decoding {K L G t Ω β : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    (target : Finset (Fin K)) (_htarget : #target = Ω)
    (M : Fin K → Finset (Finset (Fin K) × Fin β))
    (_hM : ∀ k' ∈ target, #(M k') = β ∧ ∀ pq ∈ M k', pq.1 ∈ userPacketIndices target t k')
    (e : ∀ k ∈ target, Fin β ≃ {pq // pq ∈ M k})
    (w : Fin K × Finset (Fin K) × Fin β → Fin L → ℂ)
    (hdec : ∀ (sym : Fin K × Finset (Fin K) × Fin β → ℂ) (z : Fin K → Fin G → ℂ)
      k (hk : k ∈ target) (j : Fin β),
      ((U_rx k)ᴴ *ᵥ
        (rxSignal (H k) (unicastTxSignal w sym (activeStreams target M)) (z k) -
          ∑ st ∈ cachedInterfStreams target M k, sym st • (H k *ᵥ w st))) j =
        sym (k, (e k hk j).val) + ((U_rx k)ᴴ *ᵥ (z k)) j) :
    (∀ k' ∈ target, ∀ pq ∈ M k',
      w (k', pq) ∈ LinearMap.ker (equivInterfChannelMap H U_rx target k' pq.1)) ∧
    (∀ k (_hk : k ∈ target),
      LinearIndependent ℂ fun pq : {pq // pq ∈ M k} ↦
        (U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, pq.val))) := by
  classical
  have hsingle_eval : ∀ (k : Fin K) (hk : k ∈ target)
      (st₀ : Fin K × Finset (Fin K) × Fin β)
      (hst₀ : st₀ ∈ activeStreams target M \ cachedInterfStreams target M k) (j : Fin β),
      ((U_rx k)ᴴ *ᵥ (H k *ᵥ w st₀)) j =
        if st₀ = (k, (e k hk j).val) then 1 else 0 := by
    intro k hk st₀ hst₀ j
    let sym : Fin K × Finset (Fin K) × Fin β → ℂ := fun st ↦ if st = st₀ then 1 else 0
    have h := hdec sym (fun _ ↦ 0) k hk j
    rw [cancelCachedInterference (H k) w sym (cachedInterfStreams_subset target M k) 0,
      Matrix.mulVec_zero, Pi.zero_apply, add_zero, add_zero] at h
    have hsum : (∑ st ∈ activeStreams target M \ cachedInterfStreams target M k,
        sym st • (H k *ᵥ w st)) = H k *ᵥ w st₀ := by
      have hite : (∑ st ∈ activeStreams target M \ cachedInterfStreams target M k,
          sym st • (H k *ᵥ w st)) =
          ∑ st ∈ activeStreams target M \ cachedInterfStreams target M k,
            if st = st₀ then H k *ᵥ w st else 0 :=
        Finset.sum_congr rfl fun st _ ↦ by dsimp only [sym]; split_ifs <;> simp
      rw [hite, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ (h hst₀).elim)]
    rw [hsum] at h
    simpa [sym, eq_comm] using h
  refine ⟨fun k' hk' pq hpq ↦ ?_, fun k hk ↦ ?_⟩
  · rw [mem_ker_equivInterfChannelMap_iff]
    intro k hk_int
    obtain ⟨hk, hkk', hkP⟩ := mem_interfUsers_iff.mp hk_int
    have hmem : (k', pq) ∈ activeStreams target M \ cachedInterfStreams target M k := by
      rw [Finset.mem_sdiff, mem_activeStreams_iff, cachedInterfStreams_def, Finset.mem_filter]
      exact ⟨⟨hk', hpq⟩, fun hc ↦ hkP hc.2.2⟩
    funext j
    rw [Pi.zero_apply, hsingle_eval k hk (k', pq) hmem j, ite_eq_right_iff]
    intro heq; exact (hkk' (congrArg Prod.fst heq).symm).elim
  · have hbasis : (fun m : Fin β ↦ (U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, (e k hk m).val))) =
        ⇑(Pi.basisFun ℂ (Fin β)) := by
      funext m j
      have hmem : (k, (e k hk m).val) ∈
          activeStreams target M \ cachedInterfStreams target M k := by
        rw [Finset.mem_sdiff, mem_activeStreams_iff, cachedInterfStreams_def, Finset.mem_filter]
        exact ⟨⟨hk, (e k hk m).property⟩, fun hc ↦ hc.2.1 rfl⟩
      rw [hsingle_eval k hk (k, (e k hk m).val) hmem j, Pi.basisFun_apply, Pi.single_apply]
      have heq : ((k, (e k hk m).val) = (k, (e k hk j).val)) ↔ j = m := by
        constructor
        · intro h
          exact ((e k hk).injective (Subtype.ext (Prod.mk.inj h).2)).symm
        · intro h; subst h; rfl
      simp [heq]
    have hli_e : LinearIndependent ℂ fun m : Fin β ↦
        (U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, (e k hk m).val)) := by
      rw [hbasis]
      exact (Pi.basisFun ℂ (Fin β)).linearIndependent
    simpa [Function.comp_def] using hli_e.comp (e k hk).symm (e k hk).symm.injective

end RankBounds

/-! ### 3. Repaired Theorem 1 (DoF Converse) -/

section Theorem1

/-- Repaired Theorem 1 (`\label{Th:DoF}`, `DoF.tex:222-236`): zero-forcing in
`equivInterfChannelMap`, linear independence of `(U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, pq))`, and the
equivalent interference-channel rank condition `min L ((Ω - t - 1) * β) ≤ finrank (range ...)`
jointly imply `IsDoFFeasible L G t Ω β`. -/
theorem thm_dof_converse {K L G t Ω β : ℕ} (hΩ : t + 1 ≤ Ω) (hβ : 1 ≤ β)
    {target : Finset (Fin K)} (htarget : #target = Ω) {k : Fin K} (hk : k ∈ target)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    (M : Fin K → Finset (Finset (Fin K) × Fin β))
    (hM_card : #(M k) = β)
    (hM_mem : ∀ pq ∈ M k, pq.1 ∈ userPacketIndices target t k)
    (w : Fin K × Finset (Fin K) × Fin β → Fin L → ℂ)
    (hw : ∀ pq ∈ M k, w (k, pq) ∈ LinearMap.ker (equivInterfChannelMap H U_rx target k pq.1))
    (hli : LinearIndependent ℂ fun pq : {pq // pq ∈ M k} ↦
      (U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, pq.val)))
    (hrank : ∀ P ∈ userPacketIndices target t k,
      min L ((Ω - t - 1) * β) ≤
        Module.finrank ℂ (LinearMap.range (equivInterfChannelMap H U_rx target k P))) :
    IsDoFFeasible L G t Ω β := by
  obtain ⟨hβG, _, hli_w⟩ := beta_le_G_and_linearIndependent_w_of_rx H U_rx M w hM_card hli
  obtain ⟨P, hP, hceil_le⟩ :=
    exists_packet_bucket_card_ge_ceil hΩ hβ htarget hk (M k) hM_card hM_mem
  let bucket := (M k).filter fun pq ↦ pq.1 = P
  have hli_b : LinearIndependent ℂ fun pq : {pq // pq ∈ bucket} ↦
      (⟨w (k, pq.val), by
        have hpq := Finset.mem_filter.mp pq.property
        change w (k, pq.val) ∈ LinearMap.ker (equivInterfChannelMap H U_rx target k P)
        rw [← hpq.2]
        exact hw pq.val hpq.1⟩ : LinearMap.ker (equivInterfChannelMap H U_rx target k P)) := by
    let incl : {pq // pq ∈ bucket} → {pq // pq ∈ M k} :=
      fun pq ↦ ⟨pq.val, (Finset.mem_filter.mp pq.property).1⟩
    have hincl : Function.Injective incl := fun a b h ↦ by
      cases a; cases b; simpa [incl] using h
    exact (hli_w.comp incl hincl).of_comp
      (LinearMap.ker (equivInterfChannelMap H U_rx target k P)).subtype
  have hker_ge : #bucket ≤
      Module.finrank ℂ (LinearMap.ker (equivInterfChannelMap H U_rx target k P)) := by
    simpa [Fintype.card_coe] using hli_b.fintype_card_le_finrank
  have hceil_pos : 1 ≤ Nat.ceil ((β : ℚ) / (Nat.choose (Ω - 1) t : ℚ)) := by
    rw [Nat.succ_le_iff, Nat.ceil_pos]
    exact div_pos (by exact_mod_cast hβ)
      (by exact_mod_cast Nat.choose_pos (by omega : t ≤ Ω - 1))
  have hrn := LinearMap.finrank_range_add_finrank_ker (equivInterfChannelMap H U_rx target k P)
  have hdom : Module.finrank ℂ (Fin L → ℂ) = L := by rw [Module.finrank_pi, Fintype.card_fin]
  rw [hdom] at hrn
  have hker_pos :
      1 ≤ Module.finrank ℂ (LinearMap.ker (equivInterfChannelMap H U_rx target k P)) :=
    le_trans hceil_pos (le_trans hceil_le hker_ge)
  have hrange_lt :
      Module.finrank ℂ (LinearMap.range (equivInterfChannelMap H U_rx target k P)) < L := by
    omega
  have hrk := hrank P hP
  have hm_lt : (Ω - t - 1) * β < L := by
    by_contra hge
    push Not at hge
    have hmin : min L ((Ω - t - 1) * β) = L := min_eq_left hge
    rw [hmin] at hrk
    omega
  have hrange_ge :
      (Ω - t - 1) * β ≤
        Module.finrank ℂ (LinearMap.range (equivInterfChannelMap H U_rx target k P)) := by
    rwa [min_eq_right hm_lt.le] at hrk
  have hceil_sub : Nat.ceil ((β : ℚ) / (Nat.choose (Ω - 1) t : ℚ)) ≤ L - (Ω - t - 1) * β := by
    have h1 : #bucket ≤ L - (Ω - t - 1) * β := by omega
    exact le_trans hceil_le h1
  rw [isDoFFeasible_iff_ceil]
  refine ⟨hΩ, hβ, hβG, ?_⟩
  have hZ := Int.ofNat_le.mpr hceil_sub
  rwa [Int.ofNat_sub hm_lt.le, Nat.cast_mul] at hZ

/-- Corollary of `thm_dof_converse`: exact unit-gain linear decoding plus the rank bound
`min L ((Ω - t - 1) * β) ≤ finrank (range (equivInterfChannelMap ...))` implies
`IsDoFFeasible L G t Ω β`. -/
theorem thm_dof_converse_of_exact_decoding {K L G t Ω β : ℕ} (hΩ : t + 1 ≤ Ω) (hβ : 1 ≤ β)
    {target : Finset (Fin K)} (htarget : #target = Ω) {k : Fin K} (hk : k ∈ target)
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    (M : Fin K → Finset (Finset (Fin K) × Fin β))
    (hM : ∀ k' ∈ target, #(M k') = β ∧ ∀ pq ∈ M k', pq.1 ∈ userPacketIndices target t k')
    (e : ∀ k' ∈ target, Fin β ≃ {pq // pq ∈ M k'})
    (w : Fin K × Finset (Fin K) × Fin β → Fin L → ℂ)
    (hdec : ∀ (sym : Fin K × Finset (Fin K) × Fin β → ℂ) (z : Fin K → Fin G → ℂ)
      k' (hk' : k' ∈ target) (j : Fin β),
      ((U_rx k')ᴴ *ᵥ
        (rxSignal (H k') (unicastTxSignal w sym (activeStreams target M)) (z k') -
          ∑ st ∈ cachedInterfStreams target M k', sym st • (H k' *ᵥ w st))) j =
        sym (k', (e k' hk' j).val) + ((U_rx k')ᴴ *ᵥ (z k')) j)
    (hrank : ∀ P ∈ userPacketIndices target t k,
      min L ((Ω - t - 1) * β) ≤
        Module.finrank ℂ (LinearMap.range (equivInterfChannelMap H U_rx target k P))) :
    IsDoFFeasible L G t Ω β := by
  obtain ⟨hw, hli⟩ :=
    zf_and_linearIndependent_of_exact_decoding H U_rx target htarget M hM e w hdec
  exact thm_dof_converse hΩ hβ htarget hk H U_rx M (hM k hk).1 (hM k hk).2 w
    (hw k hk) (hli k hk) hrank

end Theorem1

/-! ### 4. Alignment-Free Generic-Channel Converse When `β = G` -/

section FullRxGenericConverse

private def stackedInterfChannel {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (target : Finset (Fin K)) (k : Fin K) (P : Finset (Fin K)) :
    Matrix ({k' // k' ∈ interfUsers target k P} × Fin G) (Fin L) ℂ :=
  Matrix.of fun ⟨k', g⟩ l ↦ H k'.val g l

private lemma finrank_range_equivInterfChannelMap_eq_stacked {K L G : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (U_rx : Fin K → Matrix (Fin G) (Fin G) ℂ)
    (target : Finset (Fin K)) (k : Fin K) (P : Finset (Fin K))
    (hU : ∀ k' ∈ interfUsers target k P, IsUnit (U_rx k')) :
    Module.finrank ℂ (LinearMap.range (equivInterfChannelMap H U_rx target k P)) =
      Module.finrank ℂ
        (LinearMap.range (Matrix.mulVecLin (stackedInterfChannel H target k P))) := by
  let f := equivInterfChannelMap H U_rx target k P
  let g := Matrix.mulVecLin (stackedInterfChannel H target k P)
  have hker : LinearMap.ker f = LinearMap.ker g := by
    ext v
    rw [mem_ker_equivInterfChannelMap_iff, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hf
      ext ⟨⟨k', hk'⟩, r⟩
      have hdet_conj : (U_rx k')ᴴ.det ≠ 0 := by
        rw [Matrix.det_conjTranspose, star_ne_zero]
        exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hU k' hk'))
      have hHv : H k' *ᵥ v = 0 := by
        have hinv := congrArg (fun x ↦ (U_rx k')ᴴ⁻¹ *ᵥ x) (hf k' hk')
        rwa [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_conj),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      simpa [stackedInterfChannel, Matrix.mulVec, dotProduct] using congrFun hHv r
    · intro hg k' hk'
      have hHv : H k' *ᵥ v = 0 := by
        ext r
        have hr := congrFun hg (⟨k', hk'⟩, r)
        simpa [stackedInterfChannel, Matrix.mulVec, dotProduct] using hr
      rw [hHv, Matrix.mulVec_zero]
  have hrnf := LinearMap.finrank_range_add_finrank_ker f
  have hrng := LinearMap.finrank_range_add_finrank_ker g
  rw [hker] at hrnf
  change Module.finrank ℂ (LinearMap.range f) = Module.finrank ℂ (LinearMap.range g)
  omega

/-- When `β = G`, receive interference alignment is impossible on generic MIMO channels: there
exists an open, dense, almost-sure (under both `iidComplexGaussianChannelMeasure K G L` and
Lebesgue `volume`) set `𝒰` of channels on which any target set of size `Ω ≥ t + 1` admitting ZF
beamformers and linearly independent post-combined vectors for `G` streams per user must satisfy
`IsDoFFeasible L G t Ω G`. -/
theorem thm_dof_converse_full_rx_generic {K L G t Ω : ℕ} (hΩ : t + 1 ≤ Ω) (hG : 1 ≤ G) :
    ∃ 𝒰 : Set (Fin K → Matrix (Fin G) (Fin L) ℂ),
      IsOpen 𝒰 ∧ Dense 𝒰 ∧
      (∀ᵐ H ∂iidComplexGaussianChannelMeasure K G L, H ∈ 𝒰) ∧
      (∀ᵐ H ∂(MeasureTheory.volume :
        MeasureTheory.Measure (Fin K → Matrix (Fin G) (Fin L) ℂ)), H ∈ 𝒰) ∧
      ∀ H ∈ 𝒰, ∀ (target : Finset (Fin K)) (_htarget : #target = Ω)
        (M : Fin K → Finset (Finset (Fin K) × Fin G))
        (w : (Fin K × Finset (Fin K) × Fin G) → Fin L → ℂ)
        (U_rx : Fin K → Matrix (Fin G) (Fin G) ℂ),
        (∀ k ∈ target, #(M k) = G ∧ ∀ pq ∈ M k, pq.1 ∈ userPacketIndices target t k) →
        (∀ k' ∈ target, ∀ pq ∈ M k',
          w (k', pq) ∈ LinearMap.ker (equivInterfChannelMap H U_rx target k' pq.1)) →
        (∀ k (_hk : k ∈ target),
          LinearIndependent ℂ fun pq : {pq // pq ∈ M k} ↦
            (U_rx k)ᴴ *ᵥ (H k *ᵥ w (k, pq.val))) →
        IsDoFFeasible L G t Ω G := by
  classical
  let r : ℕ := min L ((Ω - t - 1) * G)
  have hrL : r ≤ L := min_le_left _ _
  let Idx := Σ (target : {T : Finset (Fin K) // #T = Ω}) (k : {k // k ∈ target.1}),
    {P // P ∈ userPacketIndices target.1 t k.1}
  have hr_rows (idx : Idx) :
      r ≤ Fintype.card ({k' // k' ∈ interfUsers idx.1.1 idx.2.1.1 idx.2.2.1} × Fin G) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      card_interfUsers idx.1.2 idx.2.1.2 idx.2.2.2]
    exact min_le_right _ _
  let rowEmb (idx : Idx) : Fin r ↪ {k' // k' ∈ interfUsers idx.1.1 idx.2.1.1 idx.2.2.1} × Fin G :=
    (Fin.castLEEmb (hr_rows idx)).trans
      ((Fintype.equivFin ({k' // k' ∈ interfUsers idx.1.1 idx.2.1.1 idx.2.2.1} × Fin G)).symm
        ).toEmbedding
  let colEmb : Fin r ↪ Fin L := Fin.castLEEmb hrL
  let minorPoly (idx : Idx) : MvPolynomial (Fin K × Fin G × Fin L) ℂ :=
    (Matrix.of fun i j : Fin r ↦
      MvPolynomial.X ((rowEmb idx i).1.val, (rowEmb idx i).2, colEmb j)).det
  have hminor_ne (idx : Idx) : minorPoly idx ≠ 0 := by
    let x0 : Fin K × Fin G × Fin L → ℂ := fun p ↦
      if ∃ i : Fin r, p = ((rowEmb idx i).1.val, (rowEmb idx i).2, colEmb i) then 1 else 0
    have hev : MvPolynomial.eval x0 (minorPoly idx) = 1 := by
      dsimp only [minorPoly]
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      have hmat :
          (Matrix.of fun i j : Fin r ↦
            MvPolynomial.X ((rowEmb idx i).1.val, (rowEmb idx i).2, colEmb j)).map
              (MvPolynomial.eval x0) = 1 := by
        ext i j
        simp only [Matrix.map_apply, Matrix.of_apply, MvPolynomial.eval_X, Matrix.one_apply, x0]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, ite_eq_left_iff, not_exists]
          intro h; exact (h i rfl).elim
        · simp only [hij, ↓reduceIte, ite_eq_right_iff]
          rintro ⟨i', hi'⟩
          have hrow : rowEmb idx i = rowEmb idx i' :=
            Prod.ext (Subtype.ext (congrArg Prod.fst hi'))
              (congrArg (fun p ↦ p.2.1) hi')
          have hii' : i = i' := (rowEmb idx).injective hrow
          have hji' : j = i' := colEmb.injective (congrArg (fun p ↦ p.2.2) hi')
          exact (hij (hii'.trans hji'.symm)).elim
      rw [hmat, Matrix.det_one]
    exact fun h0 ↦ zero_ne_one (by rw [h0, map_zero] at hev; exact hev)
  let F : MvPolynomial (Fin K × Fin G × Fin L) ℂ := ∏ idx : Idx, minorPoly idx
  have hF_ne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun idx _ ↦ hminor_ne idx
  let 𝒰 : Set (Fin K → Matrix (Fin G) (Fin L) ℂ) :=
    {H | MvPolynomial.eval (mimoChannelEntryEquiv K G L H) F ≠ 0}
  have h𝒰_pre : 𝒰 = (mimoChannelEntryHomeomorph K G L) ⁻¹'
      {x | MvPolynomial.eval x F ≠ 0} := by
    ext H
    have hm : (mimoChannelEntryHomeomorph K G L) H = mimoChannelEntryEquiv K G L H :=
      funext fun p ↦ by simp
    simp [𝒰, hm]
  refine ⟨𝒰,
    h𝒰_pre ▸ (isOpen_setOf_mvPolynomial_eval_ne_zero F).preimage
      (mimoChannelEntryHomeomorph K G L).continuous,
    h𝒰_pre ▸ (mimoChannelEntryHomeomorph K G L).isOpenQuotientMap.dense_preimage_iff.mpr
      (dense_setOf_mvPolynomial_eval_ne_zero hF_ne),
    ae_mvPolynomial_eval_ne_zero_iidComplexGaussian hF_ne,
    ae_mvPolynomial_eval_ne_zero_volume hF_ne, ?_⟩
  intro H hH target htarget M w U_rx hM hw hli
  have hne : target.Nonempty := Finset.card_pos.mp (by rw [htarget]; omega)
  obtain ⟨k, hk⟩ := hne
  have hU_unit : ∀ k' ∈ target, IsUnit (U_rx k') := fun k' hk' ↦
    isUnit_rxCombiner_of_linearIndependent H U_rx M w (hM k' hk').1 (hli k' hk')
  have hrank : ∀ P ∈ userPacketIndices target t k,
      min L ((Ω - t - 1) * G) ≤
        Module.finrank ℂ (LinearMap.range (equivInterfChannelMap H U_rx target k P)) := by
    intro P hP
    let idx : Idx := ⟨⟨target, htarget⟩, ⟨k, hk⟩, ⟨P, hP⟩⟩
    have hminor_eval : MvPolynomial.eval (mimoChannelEntryEquiv K G L H) (minorPoly idx) ≠ 0 := by
      have hprod : MvPolynomial.eval (mimoChannelEntryEquiv K G L H) F =
          ∏ j : Idx, MvPolynomial.eval (mimoChannelEntryEquiv K G L H) (minorPoly j) := by
        simp [F]
      have hH' : MvPolynomial.eval (mimoChannelEntryEquiv K G L H) F ≠ 0 := hH
      rw [hprod] at hH'
      exact Finset.prod_ne_zero_iff.mp hH' idx (Finset.mem_univ idx)
    let S_H := stackedInterfChannel H target k P
    let A_sub : Matrix (Fin r) (Fin r) ℂ := S_H.submatrix (rowEmb idx) colEmb
    have hA_det : A_sub.det ≠ 0 := by
      have heq : A_sub.det = MvPolynomial.eval (mimoChannelEntryEquiv K G L H) (minorPoly idx) := by
        dsimp only [minorPoly]
        rw [RingHom.map_det, RingHom.mapMatrix_apply]
        congr 1; ext i j
        simp [A_sub, S_H, stackedInterfChannel]
      rwa [heq]
    have hcol_li : LinearIndependent ℂ A_sub.col :=
      Matrix.linearIndependent_cols_of_det_ne_zero hA_det
    let f := Matrix.mulVecLin S_H
    let π : ({k' // k' ∈ interfUsers target k P} × Fin G → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
      { toFun := fun v i ↦ v (rowEmb idx i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let v_j : Fin r → LinearMap.range f := fun j ↦
      ⟨f (Pi.single (colEmb j) (1 : ℂ)), ⟨Pi.single (colEmb j) (1 : ℂ), rfl⟩⟩
    have hcomp_eq : (π.comp (LinearMap.range f).subtype) ∘ v_j = A_sub.col := by
      ext j i
      simp [v_j, π, f, A_sub, Matrix.mulVec_single, Matrix.col]
    have hv_li : LinearIndependent ℂ v_j :=
      LinearIndependent.of_comp (π.comp (LinearMap.range f).subtype) (hcomp_eq ▸ hcol_li)
    have hr_le : r ≤ Module.finrank ℂ (LinearMap.range f) := by
      simpa [Fintype.card_fin] using hv_li.fintype_card_le_finrank
    have hU_int : ∀ k' ∈ interfUsers target k P, IsUnit (U_rx k') := fun k' hk' ↦
      hU_unit k' (Finset.mem_sdiff.mp hk').1
    rw [finrank_range_equivInterfChannelMap_eq_stacked H U_rx target k P hU_int]
    exact hr_le
  exact thm_dof_converse hΩ hG htarget hk H U_rx M (hM k hk).1 (hM k hk).2 w
    (hw k hk) (hli k hk) hrank

end FullRxGenericConverse

/-! ### 5. Alignment Counterexample to Unguarded Theorem 1 When `β < G` -/

section AlignmentCounterexample

private def alignMate : Fin 4 → Fin 4
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2

private def alignVec (k : Fin 4) : Fin 2 → ℂ :=
  if k.1 < 2 then ![0, 1] else ![1, 0]

private lemma alignVec_dot_self (k : Fin 4) : alignVec k ⬝ᵥ alignVec k = 1 := by
  fin_cases k <;> simp [alignVec, dotProduct]

private lemma alignVec_dot_cross {k k' : Fin 4} (hk : k.1 < 2 ↔ ¬ k'.1 < 2) :
    alignVec k' ⬝ᵥ alignVec k = 0 := by
  fin_cases k <;> fin_cases k' <;> simp_all [alignVec, dotProduct]

private lemma alignVec_star (k : Fin 4) : star (alignVec k) = alignVec k := by
  ext i; fin_cases k <;> fin_cases i <;> simp [alignVec]

private lemma rxCombiner_conjTranspose_mulVec_eq {H_k : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : H_k.det ≠ 0) (e_k v : Fin 2 → ℂ) (he : star e_k = e_k) :
    let u : Fin 2 → ℂ := (H_kᴴ)⁻¹ *ᵥ e_k
    let U : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun g _ ↦ u g
    (Uᴴ *ᵥ (H_k *ᵥ v)) 0 = e_k ⬝ᵥ v := by
  intro u U
  have hdet_conj : H_kᴴ.det ≠ 0 := by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hdet
  have hHu : H_kᴴ *ᵥ u = e_k := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_conj),
      Matrix.one_mulVec]
  have hvecMul : star u ᵥ* H_k = star e_k := by
    ext l; have hl := congrArg star (congrFun hHu l); rw [Pi.star_apply, ← hl]
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, star_mul, mul_comm]
  have hU0 : (Uᴴ *ᵥ (H_k *ᵥ v)) 0 = star u ⬝ᵥ (H_k *ᵥ v) := by
    simp [U, Matrix.mulVec, dotProduct]
  rw [hU0, Matrix.dotProduct_mulVec, hvecMul, he]

/-- Counterexample to unguarded Theorem 1 when `β < G` under receive interference alignment:
for `(K, L, G, t, Ω, β) = (4, 2, 2, 1, 4, 1)`, `¬ IsDoFFeasible 2 2 1 4 1`, yet on the open,
dense, almost-sure (and identity-containing) set `𝒰_inv` of tuples of invertible `2 × 2` channel
matrices, every `H ∈ 𝒰_inv` admits a valid packet schedule, ZF beamformers, and receive combiners
achieving exact unit-gain linear decoding of `β = 1` stream per user. -/
theorem thm_dof_converse_counterexample_alignment :
    ¬ IsDoFFeasible 2 2 1 4 1 ∧
    let 𝒰_inv : Set (Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) := {H | ∀ k : Fin 4, (H k).det ≠ 0}
    IsOpen 𝒰_inv ∧ Dense 𝒰_inv ∧
      (∀ᵐ H ∂iidComplexGaussianChannelMeasure 4 2 2, H ∈ 𝒰_inv) ∧
      (∀ᵐ H ∂(MeasureTheory.volume :
        MeasureTheory.Measure (Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)), H ∈ 𝒰_inv) ∧
      (fun _ : Fin 4 ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ 𝒰_inv ∧
      ∀ H ∈ 𝒰_inv,
        let target : Finset (Fin 4) := Finset.univ
        ∃ (M : Fin 4 → Finset (Finset (Fin 4) × Fin 1))
          (e : ∀ k ∈ target, Fin 1 ≃ {pq // pq ∈ M k})
          (w : Fin 4 × Finset (Fin 4) × Fin 1 → Fin 2 → ℂ)
          (U_rx : Fin 4 → Matrix (Fin 2) (Fin 1) ℂ),
          (∀ k ∈ target, #(M k) = 1 ∧ ∀ pq ∈ M k, pq.1 ∈ userPacketIndices target 1 k) ∧
          (∀ k' ∈ target, ∀ pq ∈ M k',
            w (k', pq) ∈ LinearMap.ker (equivInterfChannelMap H U_rx target k' pq.1)) ∧
          (∀ (sym : Fin 4 × Finset (Fin 4) × Fin 1 → ℂ) (z : Fin 4 → Fin 2 → ℂ)
            k (hk : k ∈ target) (j : Fin 1),
            ((U_rx k)ᴴ *ᵥ
              (rxSignal (H k) (unicastTxSignal w sym (activeStreams target M)) (z k) -
                ∑ st ∈ cachedInterfStreams target M k, sym st • (H k *ᵥ w st))) j =
              sym (k, (e k hk j).val) + ((U_rx k)ᴴ *ᵥ (z k)) j) := by
  classical
  refine ⟨by decide, ?_⟩
  intro 𝒰_inv
  let F_inv : MvPolynomial (Fin 4 × Fin 2 × Fin 2) ℂ :=
    ∏ k : Fin 4, (Matrix.of fun i j : Fin 2 ↦ MvPolynomial.X (k, i, j)).det
  have hF_ne : F_inv ≠ 0 := by
    let xid : Fin 4 × Fin 2 × Fin 2 → ℂ := fun p ↦ if p.2.1 = p.2.2 then 1 else 0
    have hev : MvPolynomial.eval xid F_inv = 1 := by
      dsimp only [F_inv]; rw [map_prod]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [RingHom.map_det, RingHom.mapMatrix_apply,
        show (Matrix.of fun i j : Fin 2 ↦ MvPolynomial.X (k, i, j)).map
          (MvPolynomial.eval xid) = 1 by ext i j; simp [xid, Matrix.one_apply], Matrix.det_one]
    exact fun h0 ↦ zero_ne_one (by rw [h0, map_zero] at hev; exact hev)
  have h𝒰_eq' : 𝒰_inv = {H | MvPolynomial.eval (mimoChannelEntryEquiv 4 2 2 H) F_inv ≠ 0} := by
    ext H; simp only [𝒰_inv, Set.mem_ofPred_eq, F_inv, map_prod]
    have hdet (k : Fin 4) :
        MvPolynomial.eval (mimoChannelEntryEquiv 4 2 2 H)
            (Matrix.of fun i j : Fin 2 ↦ MvPolynomial.X (k, i, j)).det = (H k).det := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]; congr 1; ext i j; simp
    simp_rw [hdet, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left]
  have h𝒰_eq : 𝒰_inv = (mimoChannelEntryHomeomorph 4 2 2) ⁻¹'
      {x | MvPolynomial.eval x F_inv ≠ 0} := by
    rw [h𝒰_eq']; ext H
    have hm : (mimoChannelEntryHomeomorph 4 2 2) H = mimoChannelEntryEquiv 4 2 2 H :=
      funext fun p ↦ by simp
    simp [hm]
  refine ⟨h𝒰_eq ▸ (isOpen_setOf_mvPolynomial_eval_ne_zero F_inv).preimage
      (mimoChannelEntryHomeomorph 4 2 2).continuous,
    h𝒰_eq ▸ (mimoChannelEntryHomeomorph 4 2 2).isOpenQuotientMap.dense_preimage_iff.mpr
      (dense_setOf_mvPolynomial_eval_ne_zero hF_ne),
    h𝒰_eq'.symm ▸ ae_mvPolynomial_eval_ne_zero_iidComplexGaussian hF_ne,
    h𝒰_eq'.symm ▸ ae_mvPolynomial_eval_ne_zero_volume hF_ne, fun _ ↦ by simp, fun H hH ↦ ?_⟩
  intro target
  let M : Fin 4 → Finset (Finset (Fin 4) × Fin 1) := fun k ↦ {({alignMate k}, 0)}
  have hM_mem (k : Fin 4) :
      #(M k) = 1 ∧ ∀ pq ∈ M k, pq.1 ∈ userPacketIndices target 1 k := by
    refine ⟨Finset.card_singleton _, fun pq hpq ↦ ?_⟩
    rcases Finset.mem_singleton.mp hpq with rfl
    rw [mem_userPacketIndices_iff]
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩),
      Finset.card_singleton _⟩
    fin_cases k <;> decide
  let e : ∀ k ∈ target, Fin 1 ≃ {pq // pq ∈ M k} := fun k _ ↦
    { toFun := fun _ ↦ ⟨({alignMate k}, 0), Finset.mem_singleton_self _⟩
      invFun := fun _ ↦ 0
      left_inv := fun j ↦ Fin.ext (by omega)
      right_inv := fun ⟨pq, hpq⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hpq).symm }
  let w : Fin 4 × Finset (Fin 4) × Fin 1 → Fin 2 → ℂ := fun st ↦ alignVec st.1
  let U_rx : Fin 4 → Matrix (Fin 2) (Fin 1) ℂ := fun k ↦
    Matrix.of fun g _ ↦ ((H k)ᴴ⁻¹ *ᵥ alignVec k) g
  have hrx (k k' : Fin 4) :
      ((U_rx k')ᴴ *ᵥ (H k' *ᵥ alignVec k)) 0 = alignVec k' ⬝ᵥ alignVec k :=
    rxCombiner_conjTranspose_mulVec_eq (hH k') (alignVec k') (alignVec k) (alignVec_star k')
  have hw_ker : ∀ k' ∈ target, ∀ pq ∈ M k',
      w (k', pq) ∈ LinearMap.ker (equivInterfChannelMap H U_rx target k' pq.1) := by
    intro k' _ pq hpq; rcases Finset.mem_singleton.mp hpq with rfl
    rw [mem_ker_equivInterfChannelMap_iff]; intro u hu
    obtain ⟨_, huk', hu_not⟩ := mem_interfUsers_iff.mp hu
    have hcross : k'.1 < 2 ↔ ¬ u.1 < 2 := by
      fin_cases k' <;> fin_cases u <;> simp_all [alignMate]
    ext j; rw [Fin.eq_zero j, Pi.zero_apply]; dsimp only [w]
    rw [hrx k' u, alignVec_dot_cross hcross]
  refine ⟨M, e, w, U_rx, fun k _ ↦ hM_mem k, hw_ker, fun sym z k hk j ↦ ?_⟩
  rw [unicast_cache_cancel_zero_interference H U_rx target M w hw_ker sym z hk, Pi.add_apply]
  congr 1; rw [Fin.eq_zero j]
  simp only [M, Finset.sum_singleton, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w]
  rw [hrx k k, alignVec_dot_self, mul_one]; rfl

end AlignmentCounterexample

end Papers.arxiv_2407_15743
