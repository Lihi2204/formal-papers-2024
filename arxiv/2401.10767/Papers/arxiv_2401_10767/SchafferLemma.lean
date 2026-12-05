module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Mihaly
   Pituk, "Shadowing and hyperbolicity for linear delay difference equations", arXiv:2401.10767v1,
   https://arxiv.org/abs/2401.10767v1, DOI: https://doi.org/10.1017/prm.2024.124. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.Algebra.Module.Complement

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Schäffer's Lemma on Regular Covariant Subspaces in Banach Spaces

Formalization of subcomplete subspaces, discrete transition operators `U(n, m)`, and Schäffer's
lemma (`Lemma \ref{schaef}`, Schäffer 1967 Lemma 3.4) from Section 2 of Backes, Dragičević,
and Pituk (`arXiv:2401.10767`).

## Main declarations

* `Papers.«arxiv-2401.10767».IsSubcompleteSubspace`: subcompleteness of a subspace `S ≤ B` as the
  image of a bounded linear operator from a Banach space `Z`.
* `Papers.«arxiv-2401.10767».transitionOp`: discrete two-parameter transition operator
  `U(n, m) = 𝒜(n - 1) ⋯ 𝒜(m)`.
* `Papers.«arxiv-2401.10767».schaeffers_lemma`: closedness and constant finite codimension of
  every `Y(n)` in a subcomplete, algebraically regular covariant sequence when `U(n₀, m₀)` is
  compact for some `m₀ < n₀` (`Lemma \ref{schaef}`).

## Source correspondence

* `main.tex` (Section 2, lines 565–589):
  - Subcomplete subspace, transition operator `U(n, m)`, covariant sequence, algebraic regularity.
  - Lemma `\ref{schaef}`: `schaeffers_lemma`.
-/

public section

open Filter Set Metric Topology

namespace Papers.arxiv_2401_10767

universe u

/-- A subspace `S` of a Banach space `B` is *subcomplete* if it is the range of a bounded linear
operator from some Banach space `Z` in the same universe. -/
def IsSubcompleteSubspace {𝕜 : Type*} {B : Type u} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] (S : Submodule 𝕜 B) : Prop :=
  ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z) (_ : CompleteSpace Z)
    (Φ : Z →L[𝕜] B), LinearMap.range Φ.toLinearMap = S

lemma isSubcompleteSubspace_def {𝕜 : Type*} {B : Type u} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] (S : Submodule 𝕜 B) :
    IsSubcompleteSubspace S =
      (∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z) (_ : CompleteSpace Z)
        (Φ : Z →L[𝕜] B), LinearMap.range Φ.toLinearMap = S) := by
  unfold IsSubcompleteSubspace
  rfl

lemma isSubcompleteSubspace_iff {𝕜 : Type*} {B : Type u} [RCLike 𝕜] [NormedAddCommGroup B]
    [NormedSpace 𝕜 B] {S : Submodule 𝕜 B} :
    IsSubcompleteSubspace S ↔
      ∃ (Z : Type u) (_ : NormedAddCommGroup Z) (_ : NormedSpace 𝕜 Z) (_ : CompleteSpace Z)
        (Φ : Z →L[𝕜] B), LinearMap.range Φ.toLinearMap = S :=
  Iff.rfl

section SchaffersLemma

variable {𝕜 B : Type*} [RCLike 𝕜] [NormedAddCommGroup B] [NormedSpace 𝕜 B]

/-- Discrete transition operator `U(n, m) = 𝒜(n - 1) ⋯ 𝒜(m)` for `n > m` and `U(n, m) = I`
for `n ≤ m`. -/
def transitionOp (𝒜 : ℕ → (B →L[𝕜] B)) (n m : ℕ) : B →L[𝕜] B :=
  if h : m < n then
    (𝒜 (n - 1)).comp (transitionOp 𝒜 (n - 1) m)
  else
    ContinuousLinearMap.id 𝕜 B
termination_by n

@[simp]
theorem transitionOp_of_le (𝒜 : ℕ → (B →L[𝕜] B)) {n m : ℕ} (hnm : n ≤ m) :
    transitionOp 𝒜 n m = ContinuousLinearMap.id 𝕜 B := by
  rw [transitionOp, dite_eq_right (not_lt.mpr hnm)]

theorem transitionOp_succ_left (𝒜 : ℕ → (B →L[𝕜] B)) {m n : ℕ} (hmn : m ≤ n) :
    transitionOp 𝒜 (n + 1) m = (𝒜 n).comp (transitionOp 𝒜 n m) := by
  rw [transitionOp, dite_eq_left (by omega)]
  simp

theorem transitionOp_comp (𝒜 : ℕ → (B →L[𝕜] B)) {n k m : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    (transitionOp 𝒜 n k).comp (transitionOp 𝒜 k m) = transitionOp 𝒜 n m := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = k + d := ⟨n - k, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have hkd : k ≤ k + d := Nat.le_add_right k d
    rw [← Nat.add_assoc, transitionOp_succ_left 𝒜 hkd, transitionOp_succ_left 𝒜 (hmk.trans hkd),
      ContinuousLinearMap.comp_assoc, ih hkd]

/-- Key closedness criterion used in Schäffer's lemma: if `S ≤ W` is dense in a closed subspace
`W`, `S = range Φ`, and every `w ∈ W` decomposes as `T e + Φ z` with `(e, z)` bounded by `C ‖w‖`
and `T(closedBall 0 C)` relatively compact, then `S = W` is closed. -/
private lemma isClosed_of_compact_approx [CompleteSpace B]
    {S W : Submodule 𝕜 B} (hW_closed : IsClosed (W : Set B))
    (hSW_le : S ≤ W) (hSW_closure : (W : Set B) ⊆ closure (S : Set B))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z]
    (Φ : Z →L[𝕜] B) (hΦ : LinearMap.range Φ.toLinearMap = S)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : E →L[𝕜] W) {C : ℝ}
    (hdecomp : ∀ w : W, ∃ (e : E) (z : Z),
      T e + ⟨Φ z, hSW_le (hΦ ▸ LinearMap.mem_range_self _ z)⟩ = w ∧
        ‖e‖ ≤ C * ‖w‖ ∧ ‖z‖ ≤ C * ‖w‖)
    (hT_comp : IsCompact (closure (T '' Metric.closedBall (0 : E) C))) :
    IsClosed (S : Set B) := by
  have : CompleteSpace W := hW_closed.completeSpace_coe
  let Φ' : Z →L[𝕜] W :=
    Φ.codRestrict W fun z => hSW_le (hΦ ▸ LinearMap.mem_range_self _ z)
  obtain ⟨t, ht_fin, ht_cover⟩ :=
    Metric.totallyBounded_iff.mp hT_comp.totallyBounded (1 / 4) (by norm_num)
  have ht_approx : ∀ u ∈ t, ∃ z_u : Z, dist (Φ' z_u) u < 1 / 4 := by
    intro u _
    obtain ⟨y, hyS, hyu⟩ := Metric.mem_closure_iff.mp (hSW_closure u.2) (1 / 4) (by norm_num)
    obtain ⟨z_u, rfl⟩ := hΦ.symm ▸ hyS
    refine ⟨z_u, ?_⟩
    rw [Subtype.dist_eq, dist_comm]
    exact hyu
  choose z_of hz_of using ht_approx
  have : Finite t := ht_fin.to_subtype
  let imgSet : Set ℝ := insert 0 (Set.range fun u : t => ‖z_of u.1 u.2‖)
  have hb_img : BddAbove imgSet := ((Set.finite_range _).insert 0).bddAbove
  let M₀ : ℝ := sSup imgSet
  let C' : ℝ := C + M₀
  have h_approx : ∀ w : W, ∃ z' : Z, dist (Φ' z') w ≤ 1 / 2 * ‖w‖ ∧ ‖z'‖ ≤ C' * ‖w‖ := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, by simp, by simp⟩
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let c : 𝕜 := algebraMap ℝ 𝕜 ‖w‖⁻¹
    have hc_norm : ‖c‖ = ‖w‖⁻¹ := by
      simp [c, norm_algebraMap']
    have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact inv_ne_zero hw_pos.ne')
    let w₁ : W := c • w
    have hw₁_norm : ‖w₁‖ = 1 := by
      simp only [w₁, norm_smul, hc_norm]
      exact inv_mul_cancel₀ hw_pos.ne'
    obtain ⟨e, z, hez, he_norm, hz_norm⟩ := hdecomp w₁
    rw [hw₁_norm, mul_one] at he_norm hz_norm
    have hTe_mem : T e ∈ ⋃ u ∈ t, Metric.ball u (1 / 4) :=
      ht_cover (subset_closure ⟨e, mem_closedBall_zero_iff.mpr he_norm, rfl⟩)
    simp only [Set.mem_iUnion, Metric.mem_ball] at hTe_mem
    obtain ⟨u, hut, hTe_u⟩ := hTe_mem
    let zu : Z := z_of u hut
    let z' : Z := c⁻¹ • (z + zu)
    have hΦ'z' : Φ' z' - w = c⁻¹ • (Φ' (z + zu) - w₁) := by
      simp only [z', w₁, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    have hdiff1 : ‖Φ' (z + zu) - w₁‖ ≤ 1 / 2 := by
      have heq : Φ' (z + zu) - w₁ = Φ' zu - T e := by
        have hhez : T e + Φ' z = w₁ := hez
        rw [map_add, ← hhez]
        abel
      rw [heq, ← dist_eq_norm]
      calc dist (Φ' zu) (T e) ≤ dist (Φ' zu) u + dist u (T e) := dist_triangle _ u _
        _ ≤ 1 / 4 + 1 / 4 := add_le_add (hz_of u hut).le (dist_comm (T e) u ▸ hTe_u.le)
        _ = 1 / 2 := by norm_num
    refine ⟨z', ?_, ?_⟩
    · rw [dist_eq_norm, hΦ'z', norm_smul, norm_inv, hc_norm, inv_inv]
      calc ‖w‖ * ‖Φ' (z + zu) - w₁‖ ≤ ‖w‖ * (1 / 2) := by gcongr
        _ = 1 / 2 * ‖w‖ := mul_comm _ _
    · simp only [z', norm_smul, norm_inv, hc_norm, inv_inv]
      have hzu : ‖zu‖ ≤ M₀ := le_csSup hb_img (Set.mem_insert_of_mem 0 ⟨⟨u, hut⟩, rfl⟩)
      have hzz : ‖z + zu‖ ≤ C' :=
        (norm_add_le _ _).trans (add_le_add hz_norm hzu)
      calc ‖w‖ * ‖z + zu‖ ≤ ‖w‖ * C' := by gcongr
        _ = C' * ‖w‖ := mul_comm _ _
  have hSW_eq : S = W := by
    refine le_antisymm hSW_le fun w hw => ?_
    obtain ⟨z, hz, _⟩ :=
      Φ'.exists_preimage_norm_le_of_approx (show (1 / 2 : ℝ) < 1 by norm_num) h_approx ⟨w, hw⟩
    have hΦz : Φ z = w := congr_arg Subtype.val hz
    rw [← hΦz, ← hΦ]
    exact LinearMap.mem_range_self _ z
  rwa [hSW_eq]

/-- If `Y` is a subcomplete, algebraically regular covariant sequence for `𝒜 : ℕ → (B →L[𝕜] B)`
on a Banach space `B`, and `U(n₀, m₀)` is compact for some `m₀ < n₀`, then every `Y(n)` is
closed and has constant finite codimension in `B`. -/
theorem schaeffers_lemma [CompleteSpace B] (𝒜 : ℕ → (B →L[𝕜] B)) (Y : ℕ → Submodule 𝕜 B)
    (hsub : ∀ n : ℕ, IsSubcompleteSubspace (Y n))
    (hcov : ∀ n : ℕ, 𝒜 n ⁻¹' (Y (n + 1) : Set B) = (Y n : Set B))
    (hreg : ∀ n : ℕ, LinearMap.range (transitionOp 𝒜 n 0).toLinearMap ⊔ Y n = ⊤)
    {m₀ n₀ : ℕ} (hm₀n₀ : m₀ < n₀)
    (hcomp : IsCompactOperator (transitionOp 𝒜 n₀ m₀)) :
    ∀ n : ℕ, IsClosed (Y n : Set B) ∧ FiniteDimensional 𝕜 (B ⧸ Y n) ∧
      Module.finrank 𝕜 (B ⧸ Y n) = Module.finrank 𝕜 (B ⧸ Y 0) := by
  let W₀ : Submodule 𝕜 B := (Y n₀).topologicalClosure
  have hW₀_closed : IsClosed (W₀ : Set B) := (Y n₀).isClosed_topologicalClosure
  obtain ⟨Z₀, _, _, hZ₀_comp, Φ₀, hΦ₀⟩ := hsub n₀
  have : CompleteSpace Z₀ := hZ₀_comp
  have hreg_n₀ : LinearMap.range (transitionOp 𝒜 n₀ m₀).toLinearMap ⊔ Y n₀ = ⊤ := by
    have hle : LinearMap.range (transitionOp 𝒜 n₀ 0).toLinearMap ≤
        LinearMap.range (transitionOp 𝒜 n₀ m₀).toLinearMap := by
      rintro _ ⟨b, rfl⟩
      refine ⟨transitionOp 𝒜 m₀ 0 b, ?_⟩
      exact DFunLike.congr_fun (transitionOp_comp 𝒜 (Nat.zero_le m₀) hm₀n₀.le) b
    exact top_unique ((hreg n₀).symm.trans_le (sup_le_sup_right hle _))
  let Ψ : B × Z₀ →L[𝕜] B := (transitionOp 𝒜 n₀ m₀).coprod Φ₀
  have hΨ_surj : Function.Surjective Ψ := by
    intro b
    have hb : b ∈ LinearMap.range (transitionOp 𝒜 n₀ m₀).toLinearMap ⊔ Y n₀ := by
      rw [hreg_n₀]; trivial
    rw [Submodule.mem_sup] at hb
    obtain ⟨_, ⟨u, rfl⟩, y, hy, rfl⟩ := hb
    obtain ⟨z, rfl⟩ := hΦ₀.symm ▸ hy
    exact ⟨(u, z), rfl⟩
  have hΨ_open : IsOpenMap Ψ := ContinuousLinearMap.isOpenMap Ψ hΨ_surj
  have h0_nhds : Ψ '' Metric.ball (0 : B × Z₀) 1 ∈ 𝓝 (0 : B) := by
    have h0 : (0 : B) ∈ Ψ '' Metric.ball (0 : B × Z₀) 1 :=
      ⟨0, Metric.mem_ball_self zero_lt_one, map_zero Ψ⟩
    exact (hΨ_open _ Metric.isOpen_ball).mem_nhds h0
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp h0_nhds
  let π : B →L[𝕜] B ⧸ W₀ := W₀.mkQL
  have hW₀_fd : FiniteDimensional 𝕜 (B ⧸ W₀) := by
    have hball_sub : Metric.closedBall (0 : B ⧸ W₀) (r₁ / 2) ⊆
        π '' closure (transitionOp 𝒜 n₀ m₀ '' Metric.closedBall (0 : B) 1) := by
      intro q hq
      rw [mem_closedBall_zero_iff] at hq
      obtain ⟨b, rfl, hb_lt⟩ := Submodule.Quotient.norm_mk_lt q (half_pos hr₁_pos)
      have hb_ball : b ∈ Ψ '' Metric.ball (0 : B × Z₀) 1 :=
        hr₁_ball (by rw [mem_ball_zero_iff]; linarith)
      obtain ⟨⟨u, z⟩, huz_ball, huz_eq⟩ := hb_ball
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at huz_ball
        exact huz_ball.1.le
      refine ⟨transitionOp 𝒜 n₀ m₀ u,
        subset_closure ⟨u, mem_closedBall_zero_iff.mpr hu_norm, rfl⟩, ?_⟩
      have hπ_Φz : π (Φ₀ z) = 0 :=
        (Submodule.Quotient.mk_eq_zero W₀).mpr (Submodule.le_topologicalClosure _
          (hΦ₀ ▸ LinearMap.mem_range_self _ z))
      have hπ_eq : π (transitionOp 𝒜 n₀ m₀ u + Φ₀ z) = π b := congr_arg π huz_eq
      simp only [map_add, hπ_Φz, add_zero] at hπ_eq
      exact hπ_eq
    have hK_comp : IsCompact
        (π '' closure (transitionOp 𝒜 n₀ m₀ '' Metric.closedBall (0 : B) 1)) :=
      (hcomp.isCompact_closure_image_closedBall 1).image π.continuous
    exact FiniteDimensional.of_isCompact_closedBall₀ (𝕜 := 𝕜) (half_pos hr₁_pos)
      (hK_comp.of_isClosed_subset isClosed_closedBall hball_sub)
  have hn₀_closed : IsClosed (Y n₀ : Set B) := by
    obtain ⟨F₀, hF₀_compl⟩ := W₀.exists_isCompl
    have hW₀_top : Submodule.IsTopCompl W₀ F₀ :=
      Submodule.IsCompl.isTopCompl_of_finiteDimensional_quotient hF₀_compl hW₀_closed
    let PW₀ : B →L[𝕜] W₀ := W₀.projectionOntoL F₀ hW₀_top
    let Φ₀' : Z₀ →L[𝕜] W₀ :=
      Φ₀.codRestrict W₀ fun z => Submodule.le_topologicalClosure _
        (hΦ₀ ▸ LinearMap.mem_range_self _ z)
    let Θ : B × Z₀ →L[𝕜] W₀ := (PW₀.comp (transitionOp 𝒜 n₀ m₀)).coprod Φ₀'
    have hΘ_surj : Function.Surjective Θ := by
      intro w
      obtain ⟨⟨u, z⟩, huz⟩ := hΨ_surj (w : B)
      refine ⟨(u, z), ?_⟩
      have hpw : PW₀ (w : B) = w := Submodule.projectionOntoL_apply_left hW₀_top w
      have hΦz : PW₀ (Φ₀ z) = Φ₀' z :=
        Submodule.projectionOntoL_apply_left hW₀_top (Φ₀' z)
      calc Θ (u, z) = PW₀ (transitionOp 𝒜 n₀ m₀ u) + Φ₀' z := rfl
        _ = PW₀ (transitionOp 𝒜 n₀ m₀ u) + PW₀ (Φ₀ z) := by rw [hΦz]
        _ = PW₀ (Ψ (u, z)) := by simp [Ψ, map_add]
        _ = w := by rw [huz, hpw]
    obtain ⟨C₀, _, hΘ_pre⟩ := ContinuousLinearMap.exists_preimage_norm_le Θ hΘ_surj
    refine isClosed_of_compact_approx hW₀_closed (Submodule.le_topologicalClosure _)
      (fun _ hw => hw) Φ₀ hΦ₀
      (PW₀.comp (transitionOp 𝒜 n₀ m₀)) (C := C₀) (fun w => ?_) ?_
    · obtain ⟨⟨u, z⟩, huz_eq, huz_norm⟩ := hΘ_pre w
      rw [Prod.norm_def, max_le_iff] at huz_norm
      exact ⟨u, z, huz_eq, huz_norm.1, huz_norm.2⟩
    · refine ((hcomp.isCompact_closure_image_closedBall C₀).image
        PW₀.continuous).closure_of_subset ?_
      rw [ContinuousLinearMap.coe_comp, Set.image_comp]
      exact Set.image_mono subset_closure
  have hn₀_fd : FiniteDimensional 𝕜 (B ⧸ Y n₀) := by
    have heq : Y n₀ = W₀ := hn₀_closed.submodule_topologicalClosure_eq.symm
    rwa [heq]
  have hstep_back : ∀ k : ℕ,
      IsClosed (Y (k + 1) : Set B) → FiniteDimensional 𝕜 (B ⧸ Y (k + 1)) →
        IsClosed (Y k : Set B) ∧ FiniteDimensional 𝕜 (B ⧸ Y k) := by
    intro k hk1_closed hk1_fd
    have hk_closed : IsClosed (Y k : Set B) := by
      have hset : (Y k : Set B) = 𝒜 k ⁻¹' (Y (k + 1) : Set B) := (hcov k).symm
      rw [hset]
      exact hk1_closed.preimage (𝒜 k).continuous
    have hle : Y k ≤ (Y (k + 1)).comap (𝒜 k).toLinearMap := by
      intro b hb
      change b ∈ 𝒜 k ⁻¹' (Y (k + 1) : Set B)
      rwa [hcov k]
    let qmap : (B ⧸ Y k) →ₗ[𝕜] (B ⧸ Y (k + 1)) :=
      Submodule.mapQ (Y k) (Y (k + 1)) (𝒜 k).toLinearMap hle
    have hinj : Function.Injective qmap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (Y k) q
      simp only [qmap, LinearMap.mem_ker, Submodule.mapQ_apply, ContinuousLinearMap.coe_coe,
        Submodule.Quotient.mk_eq_zero] at hq ⊢
      change b ∈ 𝒜 k ⁻¹' (Y (k + 1) : Set B) at hq
      rwa [hcov k] at hq
    exact ⟨hk_closed, FiniteDimensional.of_injective qmap hinj⟩
  have h0_props : IsClosed (Y 0 : Set B) ∧ FiniteDimensional 𝕜 (B ⧸ Y 0) := by
    suffices h : ∀ d : ℕ, d ≤ n₀ →
        IsClosed (Y (n₀ - d) : Set B) ∧ FiniteDimensional 𝕜 (B ⧸ Y (n₀ - d)) by
      have h0 := h n₀ le_rfl
      rwa [Nat.sub_self] at h0
    intro d hd
    induction d with
    | zero => simpa using ⟨hn₀_closed, hn₀_fd⟩
    | succ d ih =>
      obtain ⟨hcl, hfd⟩ := ih (by omega)
      have heq : n₀ - d = (n₀ - (d + 1)) + 1 := by omega
      rw [heq] at hcl hfd
      exact hstep_back (n₀ - (d + 1)) hcl hfd
  have hstep_fwd : ∀ k : ℕ,
      IsClosed (Y k : Set B) → FiniteDimensional 𝕜 (B ⧸ Y k) →
        IsClosed (Y (k + 1) : Set B) ∧ FiniteDimensional 𝕜 (B ⧸ Y (k + 1)) := by
    intro k hk_closed hk_fd
    let Wk1 : Submodule 𝕜 B := (Y (k + 1)).topologicalClosure
    have hWk1_closed : IsClosed (Wk1 : Set B) := (Y (k + 1)).isClosed_topologicalClosure
    have hle_k : Y k ≤ Wk1.comap (𝒜 k).toLinearMap := by
      intro b hb
      apply Submodule.le_topologicalClosure
      change b ∈ 𝒜 k ⁻¹' (Y (k + 1) : Set B)
      rwa [hcov k]
    let qmap : (B ⧸ Y k) →ₗ[𝕜] (B ⧸ Wk1) := Submodule.mapQ (Y k) Wk1 (𝒜 k).toLinearMap hle_k
    have hsurj_q : Function.Surjective qmap := by
      intro q
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective Wk1 q
      have hb_reg : b ∈ LinearMap.range (transitionOp 𝒜 (k + 1) 0).toLinearMap ⊔ Y (k + 1) := by
        rw [hreg (k + 1)]; trivial
      rw [Submodule.mem_sup] at hb_reg
      obtain ⟨_, ⟨u, rfl⟩, y, hy, rfl⟩ := hb_reg
      rw [transitionOp_succ_left 𝒜 (Nat.zero_le k)]
      refine ⟨Submodule.Quotient.mk (transitionOp 𝒜 k 0 u), ?_⟩
      simp only [qmap, Submodule.mapQ_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply, Submodule.Quotient.mk_add]
      rw [(Submodule.Quotient.mk_eq_zero Wk1).mpr (Submodule.le_topologicalClosure _ hy), add_zero]
    have : FiniteDimensional 𝕜 (B ⧸ Y k) := hk_fd
    have : FiniteDimensional 𝕜 (B ⧸ Wk1) := Module.Finite.of_surjective qmap hsurj_q
    obtain ⟨Fk, hFk_compl⟩ := (Y k).exists_isCompl
    have : FiniteDimensional 𝕜 Fk :=
      ((Y k).quotientEquivOfIsCompl Fk hFk_compl).finiteDimensional
    have : CompleteSpace Fk := FiniteDimensional.completeSpace 𝕜 Fk
    obtain ⟨Fk1, hFk1_compl⟩ := Wk1.exists_isCompl
    have hWk1_top : Submodule.IsTopCompl Wk1 Fk1 :=
      Submodule.IsCompl.isTopCompl_of_finiteDimensional_quotient hFk1_compl hWk1_closed
    let PWk1 : B →L[𝕜] Wk1 := Wk1.projectionOntoL Fk1 hWk1_top
    obtain ⟨Zk1, _, _, hZk1_comp, Φk1, hΦk1⟩ := hsub (k + 1)
    have : CompleteSpace Zk1 := hZk1_comp
    let Φk1' : Zk1 →L[𝕜] Wk1 :=
      Φk1.codRestrict Wk1 fun z => Submodule.le_topologicalClosure _
        (hΦk1 ▸ LinearMap.mem_range_self _ z)
    let Tk1 : Fk →L[𝕜] Wk1 := PWk1.comp ((𝒜 k).comp Fk.subtypeL)
    let Θk1 : Fk × Zk1 →L[𝕜] Wk1 := Tk1.coprod Φk1'
    have hΘk1_surj : Function.Surjective Θk1 := by
      intro w
      have hw_reg : (w : B) ∈
          LinearMap.range (transitionOp 𝒜 (k + 1) 0).toLinearMap ⊔ Y (k + 1) := by
        rw [hreg (k + 1)]; trivial
      rw [Submodule.mem_sup] at hw_reg
      obtain ⟨_, ⟨u₀, rfl⟩, y₁, hy₁, hwy⟩ := hw_reg
      rw [transitionOp_succ_left 𝒜 (Nat.zero_le k)] at hwy
      change (𝒜 k) (transitionOp 𝒜 k 0 u₀) + y₁ = ↑w at hwy
      have hb₀_split : transitionOp 𝒜 k 0 u₀ ∈ Y k ⊔ Fk := by rw [hFk_compl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hb₀_split
      obtain ⟨yk, hyk, fk, hfk, hbk_eq⟩ := hb₀_split
      have hAyk : 𝒜 k yk ∈ Y (k + 1) := by
        change yk ∈ 𝒜 k ⁻¹' (Y (k + 1) : Set B)
        rwa [hcov k]
      obtain ⟨z₁, hz₁⟩ := hΦk1.symm ▸ (Y (k + 1)).add_mem hAyk hy₁
      refine ⟨(⟨fk, hfk⟩, z₁), ?_⟩
      have hpw : PWk1 (w : B) = w := Submodule.projectionOntoL_apply_left hWk1_top w
      have hΦz₁ : PWk1 (Φk1 z₁) = Φk1' z₁ :=
        Submodule.projectionOntoL_apply_left hWk1_top (Φk1' z₁)
      have hz₁' : Φk1 z₁ = 𝒜 k yk + y₁ := hz₁
      have h1 : (w : B) = 𝒜 k fk + Φk1 z₁ := by
        rw [hz₁', ← hwy, ← hbk_eq, map_add]
        abel
      calc Θk1 (⟨fk, hfk⟩, z₁)
          = PWk1 (𝒜 k fk) + Φk1' z₁ := rfl
        _ = PWk1 (𝒜 k fk) + PWk1 (Φk1 z₁) := by rw [hΦz₁]
        _ = PWk1 (𝒜 k fk + Φk1 z₁) := by simp [map_add]
        _ = w := by rw [← h1, hpw]
    obtain ⟨Ck1, _, hΘk1_pre⟩ := ContinuousLinearMap.exists_preimage_norm_le Θk1 hΘk1_surj
    have hk1_closed : IsClosed (Y (k + 1) : Set B) := by
      have : ProperSpace Fk := FiniteDimensional.proper_rclike 𝕜 Fk
      refine isClosed_of_compact_approx hWk1_closed (Submodule.le_topologicalClosure _)
        (fun _ hw => hw) Φk1 hΦk1 Tk1 (C := Ck1)
        (fun w => ?_) ?_
      · obtain ⟨⟨u, z⟩, huz_eq, huz_norm⟩ := hΘk1_pre w
        rw [Prod.norm_def, max_le_iff] at huz_norm
        exact ⟨u, z, huz_eq, huz_norm.1, huz_norm.2⟩
      · exact ((isCompact_closedBall (0 : Fk) Ck1).image Tk1.continuous).closure_of_subset
          Set.Subset.rfl
    have hk1_fd : FiniteDimensional 𝕜 (B ⧸ Y (k + 1)) := by
      have heq : Y (k + 1) = Wk1 := hk1_closed.submodule_topologicalClosure_eq.symm
      rwa [heq]
    exact ⟨hk1_closed, hk1_fd⟩
  have hfinrank_step : ∀ k : ℕ,
      Module.finrank 𝕜 (B ⧸ Y k) = Module.finrank 𝕜 (B ⧸ Y (k + 1)) := by
    intro k
    have hle : Y k ≤ (Y (k + 1)).comap (𝒜 k).toLinearMap := by
      intro b hb
      change b ∈ 𝒜 k ⁻¹' (Y (k + 1) : Set B)
      rwa [hcov k]
    let qmap : (B ⧸ Y k) →ₗ[𝕜] (B ⧸ Y (k + 1)) :=
      Submodule.mapQ (Y k) (Y (k + 1)) (𝒜 k).toLinearMap hle
    have hinj : Function.Injective qmap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (Y k) q
      simp only [qmap, LinearMap.mem_ker, Submodule.mapQ_apply, ContinuousLinearMap.coe_coe,
        Submodule.Quotient.mk_eq_zero] at hq ⊢
      change b ∈ 𝒜 k ⁻¹' (Y (k + 1) : Set B) at hq
      rwa [hcov k] at hq
    have hsurj : Function.Surjective qmap := by
      intro q
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (Y (k + 1)) q
      have hb_reg : b ∈ LinearMap.range (transitionOp 𝒜 (k + 1) 0).toLinearMap ⊔ Y (k + 1) := by
        rw [hreg (k + 1)]; trivial
      rw [Submodule.mem_sup] at hb_reg
      obtain ⟨_, ⟨u, rfl⟩, y, hy, rfl⟩ := hb_reg
      rw [transitionOp_succ_left 𝒜 (Nat.zero_le k)]
      refine ⟨Submodule.Quotient.mk (transitionOp 𝒜 k 0 u), ?_⟩
      simp only [qmap, Submodule.mapQ_apply, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply, Submodule.Quotient.mk_add]
      rw [(Submodule.Quotient.mk_eq_zero (Y (k + 1))).mpr hy, add_zero]
    exact (LinearEquiv.ofBijective qmap ⟨hinj, hsurj⟩).finrank_eq
  have hfinrank : ∀ n : ℕ, Module.finrank 𝕜 (B ⧸ Y n) = Module.finrank 𝕜 (B ⧸ Y 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [← hfinrank_step n, ih]
  intro n
  have hmain : IsClosed (Y n : Set B) ∧ FiniteDimensional 𝕜 (B ⧸ Y n) := by
    induction n with
    | zero => exact h0_props
    | succ n ih => exact hstep_fwd n ih.1 ih.2
  exact ⟨hmain.1, hmain.2, hfinrank n⟩

end SchaffersLemma

end Papers.arxiv_2401_10767
