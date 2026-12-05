module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11256.BoundedOrbitDichotomy
public import Papers.arxiv_2408_11256.RealSlice

import PaperLib.Topology.JordanCurve.JordanDomainCover
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.TotallyDisconnected
import TauCeti.Geometry.Manifold.Connected
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Periodic Points and Non-Total-Disconnectedness of $\partial I(H_{K,\theta,c})$ (Theorem 1.3)

Formalization of Section 5 (`\label{sec:fixed}`) and Theorem 1.3 (`\label{thm:perpts}`) of
Broderius and Fletcher, *An analogue of Green's functions for quasiregular maps*
(`arXiv:2408.11256`), under standard Lean axioms:

- `periodicPtSet`: periodic points of period $n$, $\{z \in \mathbb{C} : H_{K,\theta,c}^n(z) = z\}$.
- `exists_two_periodicPts_same_component_boundedOrbitSet`: pigeonhole argument placing two
  distinct period-$n$ points into the same cylinder disk $X_w$ and hence into the same periodic
  infinite cylinder $K_{w^\infty} \subseteq BO(H_{K,\theta,c})$.
- `not_totallyDisconnectedSpace_boundedOrbitSet_of_periodicPts` &
  `not_totallyDisconnectedSpace_frontier_escapingSet_of_periodicPts`: Theorem 1.3
  (`\label{thm:perpts}`), showing neither $BO(H_{K,\theta,c})$ nor $\partial I(H_{K,\theta,c})$ is
  totally disconnected (hence $\partial I(H_{K,\theta,c})$ is not a Cantor set).
- `exists_real_param_not_totallyDisconnected_of_four_lt`: existence of real parameters
  $c \in ((2K)^{-1} - \tfrac{1}{4}, -2/K^2)$ for $K > 4$ satisfying Theorem 1.3 with $n = 1$.
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric TauCeti
open scoped BigOperators

/-! ### 1. Periodic Points and Pigeonhole Cylinder Trapping -/

/-- Set of periodic points of period $n \in \mathbb{N}$ of $f$:
$\{z \in \mathbb{C} : f^n(z) = z\}$ (`BF_greens.tex` line 168). -/
@[expose] def periodicPtSet (f : ℂ → ℂ) (n : ℕ) : Set ℂ :=
  fixedPtSet (f^[n])

lemma periodicPtSet_def (f : ℂ → ℂ) (n : ℕ) :
    periodicPtSet f n = {z : ℂ | f^[n] z = z} := rfl

@[simp] lemma mem_periodicPtSet_iff {f : ℂ → ℂ} {n : ℕ} {z : ℂ} :
    z ∈ periodicPtSet f n ↔ f^[n] z = z := Iff.rfl

@[simp] lemma periodicPtSet_one (f : ℂ → ℂ) :
    periodicPtSet f 1 = fixedPtSet f := by
  ext z; simp [periodicPtSet]

/-- Every periodic point of period $n \ge 1$ belongs to the bounded orbit set $BO(f)$. -/
lemma periodicPtSet_subset_boundedOrbitSet {f : ℂ → ℂ} {n : ℕ} (hn : 1 ≤ n) :
    periodicPtSet f n ⊆ boundedOrbitSet f := by
  intro z hz
  change f^[n] z = z at hz
  have hper : ∀ k : ℕ, f^[k * n] z = z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, hz, ih]
  let S : Finset ℝ := (Finset.range n).image fun r ↦ ‖f^[r] z‖
  have hS_ne : S.Nonempty := ⟨‖f^[0] z‖, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩⟩
  refine ⟨max (S.max' hS_ne) 0 + 1, by positivity, fun m ↦ ?_⟩
  have hmod : m % n < n := Nat.mod_lt m hn
  have hdiv : m = m % n + (m / n) * n := (Nat.mod_add_div' m n).symm
  rw [hdiv, Function.iterate_add_apply, hper (m / n)]
  have hle : ‖f^[m % n] z‖ ≤ S.max' hS_ne :=
    Finset.le_max' S _ (Finset.mem_image.mpr ⟨m % n, Finset.mem_range.mpr hmod, rfl⟩)
  linarith [le_max_left (S.max' hS_ne) 0]

/-- Cylinder membership is closed under prepending a prefix word $u$ when $f^{|u|}(z) \in X_v$. -/
private lemma mem_cylinderDisk_append {K : ℝ} (hK : 1 < K) (θ : ℝ) {c : ℂ}
    (hc : c ∉ mandelbrotQR K θ) (u v : List Bool) (z : ℂ) :
    z ∈ cylinderDisk hK θ hc (u ++ v) ↔
      z ∈ cylinderDisk hK θ hc u ∧ (qrQuad K θ c)^[u.length] z ∈ cylinderDisk hK θ hc v := by
  induction u generalizing z with
  | nil =>
    obtain ⟨_, _, h_word, _⟩ := (cylinderDisk_spec hK θ hc).1 v
    simp only [List.nil_append, cylinderDisk_nil, List.length_nil, Function.iterate_zero_apply]
    exact ⟨fun hz ↦ ⟨h_word hz, hz⟩, fun ⟨_, hz⟩ ↦ hz⟩
  | cons b bs ih =>
    simp only [List.cons_append, cylinderDisk_cons, mem_inter_iff, mem_preimage, List.length_cons,
      Function.iterate_succ_apply]
    rw [ih (qrQuad K θ c z)]
    tauto

/-- **Pigeonhole cylinder trapping** (`BF_greens.tex` lines 634–639): If
$c \notin \mathcal{M}_{K,\theta}$
and $H_{K,\theta,c}$ has at least $2^n + 1$ periodic points of period $n \ge 1$, then two distinct
periodic points $z_1 \ne z_2$ lie in the same connected component of $BO(H_{K,\theta,c})$. -/
theorem exists_two_periodicPts_same_component_boundedOrbitSet {K : ℝ} (hK : 1 < K) (θ : ℝ)
    {c : ℂ} (hc : c ∉ mandelbrotQR K θ) {n : ℕ} (hn : 1 ≤ n)
    (hper : ∃ S : Finset ℂ, S.card = 2 ^ n + 1 ∧ (S : Set ℂ) ⊆ periodicPtSet (qrQuad K θ c) n) :
    ∃ z₁ ∈ boundedOrbitSet (qrQuad K θ c), ∃ z₂ ∈ boundedOrbitSet (qrQuad K θ c),
      z₁ ≠ z₂ ∧
      connectedComponentIn (boundedOrbitSet (qrQuad K θ c)) z₁ =
        connectedComponentIn (boundedOrbitSet (qrQuad K θ c)) z₂ := by
  classical
  obtain ⟨S, hScard, hSsub⟩ := hper
  obtain ⟨h_word, h_nested, h_part⟩ := cylinderDisk_spec hK θ hc
  have hS_bo : ∀ z ∈ S, z ∈ boundedOrbitSet (qrQuad K θ c) := fun z hz ↦
    periodicPtSet_subset_boundedOrbitSet hn (hSsub hz)
  have hS_in_union : ∀ z ∈ S, z ∈ ⋃ w : Fin n → Bool, cylinderDisk hK θ hc (List.ofFn w) := by
    intro z hz
    rw [(h_part n).2, mem_compl_iff, mem_superlevelSet_iff, not_lt,
      qrGreen_eq_zero_of_mem_boundedOrbitSet hK θ c (hS_bo z hz)]
    have ht₀_pos : 0 < qrGreen K θ c 0 := by
      apply qrGreen_pos_of_mem_escapingSet hK θ c
      rw [← compl_compl (escapingSet _), ← boundedOrbitSet_qrQuad_eq_compl hK θ c]
      exact hc
    positivity
  choose w_of hw_mem using fun z (hz : z ∈ S) ↦ mem_iUnion.mp (hS_in_union z hz)
  let φ : S → (Fin n → Bool) := fun z ↦ w_of z.1 z.2
  have hcard_lt : Fintype.card (Fin n → Bool) < Fintype.card S := by
    simp [Fintype.card_coe, hScard]
  obtain ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩, hne_sub, heq_w⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
  have hne : z₁ ≠ z₂ := fun h ↦ hne_sub (Subtype.ext h)
  let w : Fin n → Bool := w_of z₁ hz₁
  let u : List Bool := List.ofFn w
  have hz₁_u : z₁ ∈ cylinderDisk hK θ hc u := hw_mem z₁ hz₁
  have hz₂_u : z₂ ∈ cylinderDisk hK θ hc u := by
    have hw2 := hw_mem z₂ hz₂
    change z₂ ∈ cylinderDisk hK θ hc (List.ofFn (φ ⟨z₂, hz₂⟩)) at hw2
    rwa [← heq_w] at hw2
  let ω : ℕ → Bool := fun m ↦ w ⟨m % n, Nat.mod_lt m hn⟩
  have hpref_mul : ∀ k : ℕ,
      (List.ofFn fun i : Fin ((k + 1) * n) ↦ ω i.1) =
        (List.ofFn fun i : Fin (k * n) ↦ ω i.1) ++ u := by
    intro k
    apply List.ext_getElem
    · simp [u]; ring
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, u, ω]
      split_ifs with hlt
      · rfl
      · have hge : k * n ≤ i := not_lt.mp hlt
        have hlt2 : i - k * n < n := by
          rw [List.length_ofFn, Nat.add_mul, one_mul] at hi1; omega
        have hmod : i % n = i - k * n := by
          have h1 : i = (i - k * n) + k * n := by omega
          conv_lhs => rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
        congr 1; exact Fin.ext hmod
  have hz_iter_u : ∀ (z : ℂ), (qrQuad K θ c)^[n] z = z → z ∈ cylinderDisk hK θ hc u →
      ∀ k : ℕ, z ∈ cylinderDisk hK θ hc (List.ofFn fun i : Fin (k * n) ↦ ω i.1) := by
    intro z hfz hzu k
    have hper_k : ∀ m : ℕ, (qrQuad K θ c)^[m * n] z = z := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm => rw [Nat.succ_mul, Function.iterate_add_apply, hfz, ihm]
    induction k with
    | zero =>
      simp only [zero_mul, List.ofFn_zero, cylinderDisk_nil]
      exact (h_word u).2.2.1 hzu
    | succ k ih =>
      rw [hpref_mul k, mem_cylinderDisk_append]
      refine ⟨ih, ?_⟩
      have hlen : (List.ofFn fun i : Fin (k * n) ↦ ω i.1).length = k * n := List.length_ofFn
      rw [hlen, hper_k k]
      exact hzu
  have hprefix_succ : ∀ (m : ℕ),
      (List.ofFn fun i : Fin (m + 1) ↦ ω i.1) =
        (List.ofFn fun i : Fin m ↦ ω i.1) ++ [ω m] := by
    intro m
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split_ifs with hlt
      · rfl
      · have him : i = m := by simp at hi1; omega
        subst him; simp
  have hanti : Antitone fun m : ℕ ↦ cylinderDisk hK θ hc (List.ofFn fun i : Fin m ↦ ω i.1) := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih => dsimp only; rw [hprefix_succ]; exact (h_nested _ _).trans ih
  have hz_inf : ∀ (z : ℂ), (qrQuad K θ c)^[n] z = z → z ∈ cylinderDisk hK θ hc u →
      z ∈ infiniteCylinder hK θ hc ω := by
    intro z hfz hzu
    rw [infiniteCylinder_def, mem_iInter]
    intro m
    have hm_le : m ≤ m * n := Nat.le_mul_of_pos_right m hn
    exact hanti hm_le (hz_iter_u z hfz hzu m)
  have hz₁_inf : z₁ ∈ infiniteCylinder hK θ hc ω := hz_inf z₁ (hSsub hz₁) hz₁_u
  have hz₂_inf : z₂ ∈ infiniteCylinder hK θ hc ω := hz_inf z₂ (hSsub hz₂) hz₂_u
  obtain ⟨hinf, _⟩ := infiniteCylinder_spec hK θ hc
  have hcyl_sub_cc : infiniteCylinder hK θ hc ω ⊆
      connectedComponentIn (boundedOrbitSet (qrQuad K θ c)) z₁ :=
    (hinf ω).2.1.isPreconnected.subset_connectedComponentIn hz₁_inf (hinf ω).2.2
  exact ⟨z₁, hS_bo z₁ hz₁, z₂, hS_bo z₂ hz₂, hne,
    connectedComponentIn_eq (hcyl_sub_cc hz₂_inf)⟩

/-! ### 2. Theorem 1.3 (`\label{thm:perpts}`) and Real-Slice Corollary -/

/-- **Theorem 1.3 (for $BO(H_{K,\theta,c})$)** (`\label{thm:perpts}`): If
$c \notin \mathcal{M}_{K,\theta}$
and $H_{K,\theta,c}$ has at least $2^n + 1$ periodic points of period $n \ge 1$, then
$BO(H_{K,\theta,c})$ is not totally disconnected. -/
theorem not_totallyDisconnectedSpace_boundedOrbitSet_of_periodicPts {K : ℝ} (hK : 1 < K) (θ : ℝ)
    {c : ℂ} (hc : c ∉ mandelbrotQR K θ) {n : ℕ} (hn : 1 ≤ n)
    (hper : ∃ S : Finset ℂ, S.card = 2 ^ n + 1 ∧ (S : Set ℂ) ⊆ periodicPtSet (qrQuad K θ c) n) :
    ¬ TotallyDisconnectedSpace ↥(boundedOrbitSet (qrQuad K θ c)) := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hne, hcc⟩ :=
    exists_two_periodicPts_same_component_boundedOrbitSet hK θ hc hn hper
  intro htd
  have hsub :
      (connectedComponent (⟨z₁, hz₁⟩ : ↥(boundedOrbitSet (qrQuad K θ c)))).Subsingleton :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _)
      isPreconnected_connectedComponent
  have hz₂_cc : (⟨z₂, hz₂⟩ : ↥(boundedOrbitSet (qrQuad K θ c))) ∈
      connectedComponent (⟨z₁, hz₁⟩ : ↥(boundedOrbitSet (qrQuad K θ c))) := by
    rw [← ConnectedComponents.coe_eq_coe',
      ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz₂ hz₁]
    exact hcc.symm
  exact hne (congrArg Subtype.val (hsub mem_connectedComponent hz₂_cc))

/-- **Theorem 1.3** (`\label{thm:perpts}`): Let $K > 1$, $\theta \in \mathbb{R}$, and
$c \notin \mathcal{M}_{K,\theta}$. If there exists $n \ge 1$ such that $H_{K,\theta,c}$ has at
least $2^n + 1$ periodic points of period $n$, then $\partial I(H_{K,\theta,c})$ is not totally
disconnected (hence is not a Cantor set). -/
theorem not_totallyDisconnectedSpace_frontier_escapingSet_of_periodicPts {K : ℝ} (hK : 1 < K)
    (θ : ℝ)
    {c : ℂ} (hc : c ∉ mandelbrotQR K θ) {n : ℕ} (hn : 1 ≤ n)
    (hper : ∃ S : Finset ℂ, S.card = 2 ^ n + 1 ∧ (S : Set ℂ) ⊆ periodicPtSet (qrQuad K θ c) n) :
    ¬ TotallyDisconnectedSpace ↥(frontier (escapingSet (qrQuad K θ c))) := by
  obtain ⟨z₁, hz₁, z₂, hz₂, hne, hcc⟩ :=
    exists_two_periodicPts_same_component_boundedOrbitSet hK θ hc hn hper
  have hbo_eq : (boundedOrbitSet (qrQuad K θ c))ᶜ = escapingSet (qrQuad K θ c) := by
    rw [boundedOrbitSet_qrQuad_eq_compl hK θ c, compl_compl]
  let c₀ : ConnectedComponents ↥(boundedOrbitSet (qrQuad K θ c)) :=
    ConnectedComponents.mk ⟨z₁, hz₁⟩
  let C₀ : Set ℂ := Subtype.val '' (ConnectedComponents.mk ⁻¹' {c₀})
  have hC₀_eq : C₀ = connectedComponentIn (boundedOrbitSet (qrQuad K θ c)) z₁ := by
    ext z; simp only [C₀, c₀, mem_image, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq x.2 hz₁] at hx
      exact hx ▸ mem_connectedComponentIn x.2
    · intro hz
      have hzbo := connectedComponentIn_subset _ _ hz
      refine ⟨⟨z, hzbo⟩, ?_, rfl⟩
      rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hzbo hz₁]
      exact (connectedComponentIn_eq hz).symm
  have hz₁_C₀ : z₁ ∈ C₀ := hC₀_eq ▸ mem_connectedComponentIn hz₁
  have hz₂_C₀ : z₂ ∈ C₀ := hC₀_eq ▸ (hcc ▸ mem_connectedComponentIn hz₂)
  obtain ⟨hC₀_comp, hC₀_conn, hC₀c_conn, hfr_sub⟩ :=
    Topology.isConnected_compl_and_frontier_subset_of_component
      (isCompact_boundedOrbitSet_qrQuad hK θ c)
      (by rw [hbo_eq]; exact isConnected_escapingSet hK θ c) c₀
  have hfr_conn : IsConnected (frontier C₀) :=
    Topology.isConnected_frontier_of_compact_connected_compl hC₀_comp hC₀_conn hC₀c_conn
  have hfr_not_sub : ¬ (frontier C₀).Subsingleton := by
    intro hsub
    obtain ⟨p, hp⟩ := hfr_conn.nonempty
    have hfr_le : frontier C₀ ⊆ {p} := fun w hw ↦ mem_singleton_iff.mpr (hsub hw hp)
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
    have hp_conn : IsPreconnected ({p} : Set ℂ)ᶜ :=
      isPreconnected_compl_of_isDiscrete_of_one_lt_rank hrank isClosed_singleton
        Set.subsingleton_singleton.isDiscrete
    let U_p : Set ↥({p} : Set ℂ)ᶜ := {x : ↥({p} : Set ℂ)ᶜ | x.1 ∈ C₀}
    have hUp_clopen : IsClopen U_p := by
      refine ⟨hC₀_comp.isClosed.preimage continuous_subtype_val, ?_⟩
      have heq_int : U_p = Subtype.val ⁻¹' interior C₀ := by
        ext x; simp only [U_p, mem_ofPred_eq, mem_preimage]
        refine ⟨fun hxC ↦ ?_, fun hxi ↦ interior_subset hxi⟩
        have hnot_fr : x.1 ∉ frontier C₀ := fun hfr ↦ x.2 (hfr_le hfr)
        rw [frontier, hC₀_comp.isClosed.closure_eq, Set.mem_sdiff] at hnot_fr
        by_contra hnot_i; exact hnot_fr ⟨hxC, hnot_i⟩
      rw [heq_int]; exact isOpen_interior.preimage continuous_subtype_val
    have _ : ConnectedSpace ↥({p} : Set ℂ)ᶜ := isConnected_iff_connectedSpace.mp
      ⟨(Set.compl_eq_univ_sdiff {p}).symm ▸ (Set.infinite_univ.sdiff (finite_singleton p)).nonempty,
        hp_conn⟩
    have hUp_ne : U_p.Nonempty := by
      by_cases hz1p : z₁ = p
      · exact ⟨⟨z₂, fun h2p ↦ hne (hz1p.trans h2p.symm)⟩, hz₂_C₀⟩
      · exact ⟨⟨z₁, hz1p⟩, hz₁_C₀⟩
    have hUp_univ : U_p = univ := hUp_clopen.eq_univ hUp_ne
    have huniv_comp : IsCompact (univ : Set ℂ) := by
      have heq_u : (univ : Set ℂ) = {p} ∪ C₀ := by
        ext z; simp only [mem_univ, mem_union, mem_singleton_iff, true_iff]
        by_cases hzp : z = p
        · exact Or.inl hzp
        · right
          have hmem : (⟨z, hzp⟩ : ↥({p} : Set ℂ)ᶜ) ∈ univ := trivial
          rw [← hUp_univ] at hmem; exact hmem
      rw [heq_u]; exact isCompact_singleton.union hC₀_comp
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp huniv_comp.isBounded
    have hle := hR ((|R| + 1 : ℝ) : ℂ) (mem_univ _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
    linarith [le_abs_self R]
  rw [Set.not_subsingleton_iff] at hfr_not_sub
  obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩ := hfr_not_sub
  have hfr_sub_esc : frontier C₀ ⊆ frontier (escapingSet (qrQuad K θ c)) := by
    rw [← hbo_eq, frontier_compl]; exact hfr_sub
  intro htd
  have hsub_cc : (connectedComponent (⟨w₁, hfr_sub_esc hw₁⟩ :
      ↥(frontier (escapingSet (qrQuad K θ c))))).Subsingleton :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _)
      isPreconnected_connectedComponent
  have hcc_sub : frontier C₀ ⊆
      Subtype.val '' connectedComponent (⟨w₁, hfr_sub_esc hw₁⟩ :
        ↥(frontier (escapingSet (qrQuad K θ c)))) := by
    have hpre : IsPreconnected ((Subtype.val : ↥(frontier (escapingSet (qrQuad K θ c))) → ℂ) ⁻¹'
        frontier C₀) :=
      (IsEmbedding.subtypeVal.isInducing.isPreconnected_image).mp
        (by
          have himg : (Subtype.val : ↥(frontier (escapingSet (qrQuad K θ c))) → ℂ) ''
              ((Subtype.val : ↥(frontier (escapingSet (qrQuad K θ c))) → ℂ) ⁻¹' frontier C₀) =
              frontier C₀ := by
            ext z
            simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
            exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hfr_sub_esc hz, hz⟩⟩
          rw [himg]; exact hfr_conn.isPreconnected)
    have hsub1 := hpre.subset_connectedComponent
      (show (⟨w₁, hfr_sub_esc hw₁⟩ : ↥(frontier (escapingSet (qrQuad K θ c)))) ∈
        Subtype.val ⁻¹' frontier C₀ from hw₁)
    intro z hz
    exact ⟨⟨z, hfr_sub_esc hz⟩, hsub1 hz, rfl⟩
  obtain ⟨x₂, hx₂_cc, hx₂_val⟩ := hcc_sub hw₂
  have hx₂_eq : x₂ = ⟨w₁, hfr_sub_esc hw₁⟩ := hsub_cc hx₂_cc mem_connectedComponent
  exact hw_ne (hx₂_val.symm.trans (congrArg Subtype.val hx₂_eq)).symm

/-- **Section 5 Real-Slice Corollary** (`BF_greens.tex` lines 663–665): For every $K > 4$, there
exists a real parameter $c \in ((2K)^{-1} - \tfrac{1}{4}, -2/K^2)$ such that
$c \notin \mathcal{M}_{K,0}$ (so $\partial I(H_{K,0,c})$ and $BO(H_{K,0,c})$ have uncountably
many connected components) and $H_{K,0,c}$ has $4 \ge 2^1 + 1$ fixed points, so neither
$BO(H_{K,0,c})$ nor $\partial I(H_{K,0,c})$ is totally disconnected. -/
theorem exists_real_param_not_totallyDisconnected_of_four_lt {K : ℝ} (hK : 4 < K) :
    ∃ c : ℝ, c ∈ Set.Ioo ((2 * K)⁻¹ - 1 / 4) (-2 / K ^ 2) ∧
      (c : ℂ) ∉ mandelbrotQR K 0 ∧
      Uncountable (ConnectedComponents ↥(frontier (escapingSet (qrQuad K 0 (c : ℂ))))) ∧
      ¬ TotallyDisconnectedSpace ↥(boundedOrbitSet (qrQuad K 0 (c : ℂ))) ∧
      ¬ TotallyDisconnectedSpace ↥(frontier (escapingSet (qrQuad K 0 (c : ℂ)))) := by
  have hK1 : 1 < K := by linarith
  obtain ⟨c, hc, hnotM, hncard⟩ := exists_four_fixedPts_notMem_mandelbrotQR hK
  have hfin : (fixedPtSet (qrQuad K 0 (c : ℂ))).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [hncard]; norm_num)
  have hle : 2 ^ 1 + 1 ≤ hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, hncard]; norm_num
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle
  have hper : ∃ S : Finset ℂ, S.card = 2 ^ 1 + 1 ∧
      (S : Set ℂ) ⊆ periodicPtSet (qrQuad K 0 (c : ℂ)) 1 :=
    ⟨S, hS_card, fun z hz ↦ by
      rw [periodicPtSet_one]
      exact hfin.mem_toFinset.mp (hS_sub hz)⟩
  exact ⟨c, hc, hnotM,
    uncountable_connectedComponents_frontier_escapingSet_of_notMem_mandelbrotQR hK1 0 hnotM,
    not_totallyDisconnectedSpace_boundedOrbitSet_of_periodicPts hK1 0 hnotM le_rfl hper,
    not_totallyDisconnectedSpace_frontier_escapingSet_of_periodicPts hK1 0 hnotM le_rfl hper⟩

end Papers.arxiv_2408_11256
