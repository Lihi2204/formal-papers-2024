module

public import Mathlib.Analysis.Normed.Group.Basic
public import Papers.arxiv_2408_01913.Potential
public import Papers.arxiv_2408_01913.SobolevNorm

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Duplicate
import Mathlib.Logic.Relation

/-!
# Multiscale Block Enlargement, Cluster Diameters, and Diophantine Multiplicity

This module formalizes the geometric and combinatorial block-enlargement machinery for multiscale
analysis of quasi-periodic operators on $\mathbb{Z}^d$: multi-scale block reachability and the
inductive cluster diameter bound (`blockCluster_diam_le`), finite lattice-set cluster enlargement on
half-integer shifted lattices (`enlargeLatticeSet`) with symmetry and closure properties,
Diophantine local multiplicity estimates (`card_blocks_near_le_of_diophantine`) with integer-lattice
enlargement (`enlargeIntegerFinset`), and top-down nested enlargement for pairwise-disjoint block
hierarchies (`enlargeNestedFinset`).

## Main declarations

* `BlockStep`, `BlockReachable`: single-step overlap relation and reflexive
  transitive closure on finite subsets of $\mathbb{R}^d$.
* `blockCluster_diam_le`: inductive multi-scale cluster diameter bound via minimum-length
  paths and local multiplicity bounds.
* `enlargeLatticeSet`: finite enlargement of a lattice subset closed under a family of
  blocks on $\mathbb{Z}^d + L/2$, with `subset_enlargeLatticeSet`,
  `enlargeLatticeSet_subset_shiftedLattice`, `enlargeLatticeSet_dist_le`,
  `enlargeLatticeSet_closed`, and `enlargeLatticeSet_symm`.
* `card_blocks_near_le_of_diophantine`: Diophantine local multiplicity bound for resonant
  blocks centered on $\mathbb{Z}^d + L/2$.
* `intToReal`, `enlargeIntegerFinset`: integer-lattice embedding and
  enlargement corollary on $\mathbb{Z}^d$.
* `enlargeNestedFinset`: top-down nested enlargement for pairwise-disjoint block
  hierarchies on $\mathbb{Z}^d$.

## Source correspondence

Supports the geometric block-enlargement construction in Theorem `\ref{ge}` (`\eqref{tl}`),
Section 4 (`(\mathbf{a})_s`, `(\mathbf{a1})_s`, `(\mathbf{a2})_s`, `(\mathbf{b})_s`,
`(\mathbf{c})_s`, lines 673–721, 1666–1694, 1973–2002), and Sections 5–8 of Yunfeng Shi and Li Wen,
*Green's function estimates for quasi-periodic operators on $\mathbb{Z}^d$ with power-law
long-range hopping* (`arXiv:2408.01913v2`).
-/

public section

namespace Papers.arxiv_2408_01913

/-! ### 1. Multi-scale block reachability & cluster diameter bound -/

section BlockCluster

variable {d : ℕ}

/-- Single-step intersection relation between blocks belonging to a family `ℱ`. -/
def BlockStep (ℱ : Set (Finset (Fin d → ℝ))) (B₁ B₂ : Finset (Fin d → ℝ)) : Prop :=
  B₁ ∈ ℱ ∧ B₂ ∈ ℱ ∧ (B₁ ∩ B₂).Nonempty

theorem blockStep_def (ℱ : Set (Finset (Fin d → ℝ))) (B₁ B₂ : Finset (Fin d → ℝ)) :
    BlockStep ℱ B₁ B₂ ↔ B₁ ∈ ℱ ∧ B₂ ∈ ℱ ∧ (B₁ ∩ B₂).Nonempty := by rfl

@[grind =] theorem blockStep_iff (ℱ : Set (Finset (Fin d → ℝ)))
    (B₁ B₂ : Finset (Fin d → ℝ)) :
    BlockStep ℱ B₁ B₂ ↔ B₁ ∈ ℱ ∧ B₂ ∈ ℱ ∧ (B₁ ∩ B₂).Nonempty := Iff.rfl

/-- Symmetry of the single-step overlap relation `BlockStep`. -/
theorem blockStep_symm {ℱ : Set (Finset (Fin d → ℝ))} {B₁ B₂ : Finset (Fin d → ℝ)}
    (h : BlockStep ℱ B₁ B₂) : BlockStep ℱ B₂ B₁ :=
  ⟨h.2.1, h.1, by rw [Finset.inter_comm]; exact h.2.2⟩

/-- Monotonicity of `BlockStep` under enlarging the block family. -/
theorem blockStep_mono {ℱ₁ ℱ₂ : Set (Finset (Fin d → ℝ))} (hℱ : ℱ₁ ⊆ ℱ₂)
    {B₁ B₂ : Finset (Fin d → ℝ)} (h : BlockStep ℱ₁ B₁ B₂) : BlockStep ℱ₂ B₁ B₂ :=
  ⟨hℱ h.1, hℱ h.2.1, h.2.2⟩

/-- Reflexive transitive closure of `BlockStep ℱ` on finite subsets of `Fin d → ℝ`. -/
def BlockReachable (ℱ : Set (Finset (Fin d → ℝ))) :
    Finset (Fin d → ℝ) → Finset (Fin d → ℝ) → Prop :=
  Relation.ReflTransGen (BlockStep ℱ)

theorem blockReachable_def (ℱ : Set (Finset (Fin d → ℝ))) :
    BlockReachable ℱ = Relation.ReflTransGen (BlockStep ℱ) := by rfl

/-- Reflexivity of `BlockReachable`. -/
@[refl] theorem blockReachable_refl (ℱ : Set (Finset (Fin d → ℝ))) (B : Finset (Fin d → ℝ)) :
    BlockReachable ℱ B B := Relation.ReflTransGen.refl

/-- Symmetry of `BlockReachable`. -/
theorem blockReachable_symm {ℱ : Set (Finset (Fin d → ℝ))} {B₁ B₂ : Finset (Fin d → ℝ)}
    (h : BlockReachable ℱ B₁ B₂) : BlockReachable ℱ B₂ B₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (blockStep_symm hbc) ih

/-- Transitivity of `BlockReachable`. -/
theorem blockReachable_trans {ℱ : Set (Finset (Fin d → ℝ))} {B₁ B₂ B₃ : Finset (Fin d → ℝ)}
    (h₁ : BlockReachable ℱ B₁ B₂) (h₂ : BlockReachable ℱ B₂ B₃) :
    BlockReachable ℱ B₁ B₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Monotonicity of `BlockReachable` under enlarging the block family. -/
theorem blockReachable_mono {ℱ₁ ℱ₂ : Set (Finset (Fin d → ℝ))} (hℱ : ℱ₁ ⊆ ℱ₂)
    {B₁ B₂ : Finset (Fin d → ℝ)} (h : BlockReachable ℱ₁ B₁ B₂) :
    BlockReachable ℱ₂ B₁ B₂ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (blockStep_mono hℱ hbc)

/-- Any block reachable from a member of `ℱ` also belongs to `ℱ`. -/
theorem blockReachable_mem_right {ℱ : Set (Finset (Fin d → ℝ))} {B₁ B₂ : Finset (Fin d → ℝ)}
    (hB₁ : B₁ ∈ ℱ) (h : BlockReachable ℱ B₁ B₂) : B₂ ∈ ℱ := by
  induction h with
  | refl => exact hB₁
  | tail _ hbc _ => exact hbc.2.1

private lemma duplicate_split {α : Type*} {x : α} :
    ∀ {l : List α}, List.Duplicate x l →
      ∃ l₁ l₂ l₃ : List α, l = l₁ ++ x :: l₂ ++ x :: l₃
  | [], h => absurd h (List.not_duplicate_nil x)
  | y :: l, h => by
      rw [List.duplicate_cons_iff] at h
      rcases h with ⟨rfl, hx⟩ | hx
      · obtain ⟨l₂, l₃, rfl⟩ := List.mem_iff_append.mp hx; exact ⟨[], l₂, l₃, by simp⟩
      · obtain ⟨l₁, l₂, l₃, rfl⟩ := duplicate_split hx; exact ⟨y :: l₁, l₂, l₃, by simp⟩

private lemma exists_min_chain_of_blockReachable {ℱ : Set (Finset (Fin d → ℝ))}
    {B₁ B₂ : Finset (Fin d → ℝ)} (hB₁ : B₁ ∈ ℱ) (h : BlockReachable ℱ B₁ B₂) :
    ∃ l : List (Finset (Fin d → ℝ)), ∃ hl : l ≠ [],
      l.IsChain (BlockStep ℱ) ∧ l.head hl = B₁ ∧ l.getLast hl = B₂ ∧
      l.Nodup ∧ (∀ B ∈ l, B ∈ ℱ) := by
  classical
  have hEx : ∃ n : ℕ, ∃ l : List (Finset (Fin d → ℝ)), ∃ hl : l ≠ [],
      l.length = n ∧ l.IsChain (BlockStep ℱ) ∧ l.head hl = B₁ ∧ l.getLast hl = B₂ := by
    obtain ⟨l, hl, hc, hh, hg⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen h
    exact ⟨l.length, l, hl, rfl, hc, hh, hg⟩
  let n := Nat.find hEx
  obtain ⟨l, hl, hlen, hc, hh, hg⟩ := Nat.find_spec hEx
  have hmem : ∀ B ∈ l, B ∈ ℱ :=
    hc.induction (· ∈ ℱ) l (fun _ _ hstep _ ↦ hstep.2.1) (fun _ ↦ hh ▸ hB₁)
  have hnodup : l.Nodup := by
    by_contra hdup
    obtain ⟨B, hsub⟩ := List.exists_duplicate_iff_not_nodup.mpr hdup
    obtain ⟨l₁, l₂, l₃, rfl⟩ := duplicate_split hsub
    let l' : List (Finset (Fin d → ℝ)) := l₁ ++ B :: l₃
    have hl' : l' ≠ [] := by simp [l']
    have hsplit1 : (l₁ ++ B :: (l₂ ++ B :: l₃)).IsChain (BlockStep ℱ) := by
      simpa [List.append_assoc, List.cons_append] using hc
    rw [List.isChain_split] at hsplit1
    have hsplit3 : (B :: l₂ ++ B :: l₃).IsChain (BlockStep ℱ) := by
      simpa [List.cons_append] using hsplit1.2
    rw [List.isChain_split] at hsplit3
    have hc' : l'.IsChain (BlockStep ℱ) := by
      dsimp only [l']; rw [List.isChain_split]; exact ⟨hsplit1.1, hsplit3.2⟩
    have hh' : l'.head hl' = B₁ := by
      cases l₁ with
      | nil => simp only [List.nil_append] at hh; simpa [l'] using hh
      | cons a t => simp only [List.cons_append, List.head_cons] at hh ⊢; exact hh
    have hg' : l'.getLast hl' = B₂ := by
      have hg_eq : (l₁ ++ B :: l₂ ++ B :: l₃).getLast hl = (B :: l₃).getLast (by simp) := by
        simp [List.append_assoc]
      have hg'_eq : l'.getLast hl' = (B :: l₃).getLast (by simp) := by simp [l']
      rw [hg'_eq, ← hg_eq, hg]
    have hlen_lt : l'.length < n := by
      dsimp only [n]; rw [← hlen]; simp only [l', List.length_append, List.length_cons]; omega
    exact Nat.find_min hEx hlen_lt ⟨l', hl', rfl, hc', hh', hg'⟩
  exact ⟨l, hl, hc, hh, hg, hnodup, hmem⟩

private lemma chain_prefix_before_pred {α : Type*} (p : α → Prop) :
    ∀ l : List α, ∀ b ∈ l, p b →
      ∃ l₁ b₁ l₂, l = l₁ ++ b₁ :: l₂ ∧ (∀ x ∈ l₁, ¬p x) ∧ p b₁ := by
  classical
  intro l; induction l with
  | nil => intro _ hb _; simp at hb
  | cons a l ih =>
      intro b hb hpb
      by_cases ha : p a
      · exact ⟨[], a, l, rfl, by simp, ha⟩
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact absurd hpb ha
        · obtain ⟨l₁, b₁, l₂, rfl, hl₁, hb₁⟩ := ih b hb' hpb
          exact ⟨a :: l₁, b₁, l₂, rfl, fun x hx ↦
            (List.mem_cons.mp hx).elim (fun h ↦ h ▸ ha) (hl₁ x), hb₁⟩

private lemma chain_of_sub_chain {ℱ₁ ℱ₂ : Set (Finset (Fin d → ℝ))}
    {l : List (Finset (Fin d → ℝ))} (hc : l.IsChain (BlockStep ℱ₂)) (hsub : ∀ B ∈ l, B ∈ ℱ₁) :
    l.IsChain (BlockStep ℱ₁) :=
  hc.imp_of_mem_imp fun a b ha hb hab ↦ ⟨hsub a ha, hsub b hb, hab.2.2⟩

private lemma dist_le_of_chain_endpoints {ℱ_low : Set (Finset (Fin d → ℝ))} {M_low : ℝ}
    (hIH : ∀ B₁ B₂, B₁ ∈ ℱ_low → BlockReachable ℱ_low B₁ B₂ →
      ∀ x ∈ B₁, ∀ y ∈ B₂, ‖x - y‖ ≤ M_low)
    {l : List (Finset (Fin d → ℝ))} (hl : l ≠ []) (hc : l.IsChain (BlockStep ℱ_low))
    (hhead : l.head hl ∈ ℱ_low) :
    ∀ x ∈ l.head hl, ∀ y ∈ l.getLast hl, ‖x - y‖ ≤ M_low :=
  hIH (l.head hl) (l.getLast hl) hhead <|
    (hc.induction (BlockReachable ℱ_low (l.head hl) ·) l
      (fun _ _ hstep hprev ↦ hprev.tail hstep) (fun _ ↦ Relation.ReflTransGen.refl))
      (l.getLast hl) (List.getLast_mem hl)

private lemma blockChain_top_bound {d : ℕ} {ℱ_low ℱ_top : Set (Finset (Fin d → ℝ))}
    (pTop : Finset (Fin d → ℝ) → Bool) (hpTop : ∀ B, pTop B = true ↔ B ∈ ℱ_top)
    {R_top M_low : ℝ} (hR : 0 ≤ R_top) (hM : 0 ≤ M_low)
    (hDiam : ∀ B ∈ ℱ_top, ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≤ R_top)
    (hIH : ∀ B₁ B₂, B₁ ∈ ℱ_low → BlockReachable ℱ_low B₁ B₂ →
      ∀ x ∈ B₁, ∀ y ∈ B₂, ‖x - y‖ ≤ M_low) :
    ∀ (k : ℕ) (l : List (Finset (Fin d → ℝ))) (hl : l ≠ []),
      l.IsChain (BlockStep (ℱ_low ∪ ℱ_top)) → l.countP pTop ≤ k →
      (∀ B ∈ l, B ∈ ℱ_low ∪ ℱ_top) →
      ∀ x ∈ l.head hl, ∀ y ∈ l.getLast hl,
        ‖x - y‖ ≤ (k : ℝ) * R_top + ((k + 1 : ℕ) : ℝ) * M_low := by
  intro k; induction k with
  | zero =>
      intro l hl hc hcnt hmem x hx y hy
      have hnone : ∀ B ∈ l, B ∉ ℱ_top := fun B hB hBtop ↦ by
        have hpos : 0 < l.countP pTop := List.countP_pos_iff.mpr ⟨B, hB, (hpTop B).mpr hBtop⟩
        omega
      have hlow : ∀ B ∈ l, B ∈ ℱ_low := fun B hB ↦ (hmem B hB).elim id fun h ↦ absurd h (hnone B hB)
      simpa using dist_le_of_chain_endpoints hIH hl (chain_of_sub_chain hc hlow)
        (hlow _ (List.head_mem hl)) x hx y hy
  | succ k ih =>
      intro l hl hc hcnt hmem x hx y hy
      by_cases hex : ∃ B ∈ l, B ∈ ℱ_top
      · obtain ⟨B₀, hB₀l, hB₀top⟩ := hex
        obtain ⟨l₁, B, l₂, rfl, hl₁_not_top, hBtop⟩ :=
          chain_prefix_before_pred (· ∈ ℱ_top) l B₀ hB₀l hB₀top
        have hstep_split : (l₁ ++ B :: l₂).IsChain (BlockStep (ℱ_low ∪ ℱ_top)) := hc
        rw [List.isChain_split] at hstep_split
        have hx_B : ∃ x' ∈ B, ‖x - x'‖ ≤ M_low := by
          cases l₁ with
          | nil =>
              simp only [List.nil_append, List.head_cons] at hx
              exact ⟨x, hx, by simpa using hM⟩
          | cons A t =>
              have hA_t_ne : A :: t ≠ [] := List.cons_ne_nil A t
              have h_A_t_low : ∀ C ∈ A :: t, C ∈ ℱ_low := fun C hC ↦ by
                have hCmem : C ∈ A :: t ++ B :: l₂ := by
                  simp only [List.mem_append, List.mem_cons]
                  rcases List.mem_cons.mp hC with rfl | hCt
                  · left; left; rfl
                  · left; right; exact hCt
                exact (hmem C hCmem).elim id fun h ↦ absurd h (hl₁_not_top C hC)
              obtain ⟨x', hx'_inter⟩ :=
                (hstep_split.1.rel_getLast_head_of_append hA_t_ne (by simp)).2.2
              exact ⟨x', (Finset.mem_inter.mp hx'_inter).2, dist_le_of_chain_endpoints hIH hA_t_ne
                (chain_of_sub_chain hstep_split.1.left_of_append h_A_t_low)
                (h_A_t_low _ (List.head_mem hA_t_ne)) x (by simpa using hx)
                x' (Finset.mem_inter.mp hx'_inter).1⟩
        obtain ⟨x', hx'_B, hx_le⟩ := hx_B
        have hy_B : ∃ y' ∈ B, ‖y' - y‖ ≤ (k : ℝ) * R_top + ((k + 1 : ℕ) : ℝ) * M_low := by
          cases l₂ with
          | nil =>
              have hyB : y ∈ B := by
                have hgl : (l₁ ++ [B]).getLast hl = B := by simp
                rwa [hgl] at hy
              exact ⟨y, hyB, by
                have hnn : 0 ≤ (k : ℝ) * R_top + ((k + 1 : ℕ) : ℝ) * M_low := by positivity
                simpa using hnn⟩
          | cons C r =>
              have hCr_ne : C :: r ≠ [] := List.cons_ne_nil C r
              have hmem_Cr : ∀ D ∈ C :: r, D ∈ ℱ_low ∪ ℱ_top := fun D hD ↦ by
                apply hmem; simp only [List.mem_append, List.mem_cons]
                right; right; exact List.mem_cons.mp hD
              have hcnt_eq : (l₁ ++ B :: C :: r).countP pTop =
                  l₁.countP pTop + (1 + (C :: r).countP pTop) := by
                rw [List.countP_append, List.countP_cons, (hpTop B).mpr hBtop]; simp [add_comm]
              have hcnt_Cr : (C :: r).countP pTop ≤ k := by omega
              have hy_last : y ∈ (C :: r).getLast hCr_ne := by
                have hgl : (l₁ ++ B :: C :: r).getLast hl = (C :: r).getLast hCr_ne := by
                  simp [List.getLast_append_of_ne_nil]
                rwa [hgl] at hy
              have hstep_BC : BlockStep (ℱ_low ∪ ℱ_top) B C := by
                have hc2 := hstep_split.2; rw [List.isChain_cons_cons] at hc2; exact hc2.1
              obtain ⟨y', hy'_inter⟩ := hstep_BC.2.2
              exact ⟨y', (Finset.mem_inter.mp hy'_inter).1,
                ih (C :: r) hCr_ne hstep_split.2.tail hcnt_Cr hmem_Cr y'
                  (by simpa using (Finset.mem_inter.mp hy'_inter).2) y hy_last⟩
        obtain ⟨y', hy'_B, hy_le⟩ := hy_B
        have hB_diam : ‖x' - y'‖ ≤ R_top := hDiam B hBtop x' hx'_B y' hy'_B
        calc ‖x - y‖ = ‖(x - x') + (x' - y') + (y' - y)‖ := by abel_nf
          _ ≤ ‖(x - x') + (x' - y')‖ + ‖y' - y‖ := norm_add_le _ _
          _ ≤ (‖x - x'‖ + ‖x' - y'‖) + ‖y' - y‖ := by gcongr; exact norm_add_le _ _
          _ ≤ M_low + R_top + ((k : ℝ) * R_top + ((k + 1 : ℕ) : ℝ) * M_low) := by gcongr
          _ = ((k + 1 : ℕ) : ℝ) * R_top + ((k + 1 + 1 : ℕ) : ℝ) * M_low := by push_cast; ring
      · push Not at hex
        have hlow : ∀ B ∈ l, B ∈ ℱ_low := fun B hB ↦ (hmem B hB).elim id fun h ↦ absurd h (hex B hB)
        have hle := dist_le_of_chain_endpoints hIH hl (chain_of_sub_chain hc hlow)
          (hlow _ (List.head_mem hl)) x hx y hy
        calc ‖x - y‖ ≤ M_low := hle
          _ ≤ ((k + 1 : ℕ) : ℝ) * R_top + ((k + 1 + 1 : ℕ) : ℝ) * M_low := by
              push_cast; nlinarith

private lemma chain_exit_to_entry_uniform {d : ℕ} {ℱ_low ℱ_top : Set (Finset (Fin d → ℝ))}
    (pTop : Finset (Fin d → ℝ) → Bool) (hpTop : ∀ B, pTop B = true ↔ B ∈ ℱ_top)
    {R_top M_low : ℝ} (hR : 0 ≤ R_top) (hM : 0 ≤ M_low)
    (hDiam : ∀ B ∈ ℱ_top, ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≤ R_top)
    (hIH : ∀ B₁ B₂, B₁ ∈ ℱ_low → BlockReachable ℱ_low B₁ B₂ →
      ∀ x ∈ B₁, ∀ y ∈ B₂, ‖x - y‖ ≤ M_low)
    {B₀ B₁ C : Finset (Fin d → ℝ)} {l₁ l₂ : List (Finset (Fin d → ℝ))}
    (hB₀_top : B₀ ∈ ℱ_top) (hC_top : C ∈ ℱ_top)
    (hc : (B₀ :: B₁ :: (l₁ ++ [C] ++ l₂)).IsChain (BlockStep (ℱ_low ∪ ℱ_top)))
    (hmem : ∀ B ∈ B₀ :: B₁ :: (l₁ ++ [C] ++ l₂), B ∈ ℱ_low ∪ ℱ_top)
    {x₀ : Fin d → ℝ} (hx₀_B₁ : x₀ ∈ B₁)
    {k : ℕ} (hcnt : (B₀ :: B₁ :: (l₁ ++ [C])).countP pTop ≤ k + 1) :
    ∃ y ∈ C, ‖y - x₀‖ ≤ (k : ℝ) * (R_top + M_low) := by
  have hprefix_ne : B₁ :: l₁ ≠ [] := by simp
  have hc_pre : ((B₀ :: B₁ :: l₁ ++ [C]) ++ l₂).IsChain (BlockStep (ℱ_low ∪ ℱ_top)) := by
    simpa [List.append_assoc, List.cons_append] using hc
  have hc_pre' : (B₀ :: (B₁ :: l₁) ++ [C]).IsChain (BlockStep (ℱ_low ∪ ℱ_top)) := by
    simpa [List.append_assoc, List.cons_append] using hc_pre.left_of_append
  have hc_tail_pre : ((B₁ :: l₁) ++ [C]).IsChain (BlockStep (ℱ_low ∪ ℱ_top)) := by
    simpa [List.cons_append] using hc_pre'.tail
  obtain ⟨y, hy_inter⟩ := (hc_tail_pre.rel_getLast_head_of_append hprefix_ne (by simp)).2.2
  have hmem_mid : ∀ D ∈ B₁ :: l₁, D ∈ ℱ_low ∪ ℱ_top := fun D hD ↦ by
    apply hmem; simp only [List.mem_cons, List.mem_append, List.append_assoc] at hD ⊢
    exact hD.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inl h)))
  have hcnt_B₀ : (B₁ :: (l₁ ++ [C])).countP pTop ≤ k := by
    rw [List.countP_cons, (hpTop B₀).mpr hB₀_top] at hcnt; simp only [↓reduceIte] at hcnt; omega
  have hcnt_C : (B₁ :: l₁).countP pTop + 1 = (B₁ :: (l₁ ++ [C])).countP pTop := by
    rw [show B₁ :: (l₁ ++ [C]) = (B₁ :: l₁) ++ [C] from rfl, List.countP_append, List.countP_cons]
    simp [(hpTop C).mpr hC_top]
  cases k with
  | zero => omega
  | succ k' =>
      have hbound := blockChain_top_bound pTop hpTop hR hM hDiam hIH k' (B₁ :: l₁) hprefix_ne
        hc_tail_pre.left_of_append (by omega) hmem_mid x₀ (by simpa using hx₀_B₁)
        y (Finset.mem_inter.mp hy_inter).1
      refine ⟨y, (Finset.mem_inter.mp hy_inter).2, ?_⟩
      rw [norm_sub_rev]
      calc ‖x₀ - y‖ ≤ (k' : ℝ) * R_top + ((k' + 1 : ℕ) : ℝ) * M_low := hbound
        _ ≤ ((k' + 1 : ℕ) : ℝ) * (R_top + M_low) := by push_cast; nlinarith

private lemma list_prefix_of_countP_ge {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (k : ℕ), 1 ≤ k → k ≤ l.countP p →
      ∃ l₁ b l₂, l = l₁ ++ b :: l₂ ∧ p b = true ∧ (l₁ ++ [b]).countP p = k := by
  intro l; induction l with
  | nil => intro k hk1 hle; simp at hle; omega
  | cons a l ih =>
      intro k hk1 hle; rw [List.countP_cons] at hle
      by_cases ha : p a = true
      · rw [ha] at hle; simp only [↓reduceIte] at hle
        rcases eq_or_lt_of_le hk1 with rfl | hk_gt
        · exact ⟨[], a, l, rfl, ha, by simp [ha]⟩
        · obtain ⟨l₁, b, l₂, rfl, hb, hcnt⟩ := ih (k - 1) (by omega) (by omega)
          exact ⟨a :: l₁, b, l₂, rfl, hb, by simp [ha, hcnt]; omega⟩
      · have hfa : p a = false := Bool.eq_false_iff.mpr ha
        rw [hfa] at hle; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hle
        obtain ⟨l₁, b, l₂, rfl, hb, hcnt⟩ := ih k hk1 hle
        exact ⟨a :: l₁, b, l₂, rfl, hb, by simp [hfa, hcnt]⟩

private lemma chain_head_exit_point {d : ℕ} {ℱ_low ℱ_top : Set (Finset (Fin d → ℝ))}
    (pTop : Finset (Fin d → ℝ) → Bool) (hpTop : ∀ B, pTop B = true ↔ B ∈ ℱ_top)
    {R_top M_low : ℝ} (hR : 0 ≤ R_top) (hM : 0 ≤ M_low)
    (hDiam : ∀ B ∈ ℱ_top, ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≤ R_top)
    (hIH : ∀ B₁ B₂, B₁ ∈ ℱ_low → BlockReachable ℱ_low B₁ B₂ →
      ∀ x ∈ B₁, ∀ y ∈ B₂, ‖x - y‖ ≤ M_low)
    (m : ℕ)
    (hMult : ∀ x₀ : Fin d → ℝ, ∀ S : Finset (Finset (Fin d → ℝ)),
      (S : Set (Finset (Fin d → ℝ))) ⊆ ℱ_top →
      (∀ B ∈ S, ∃ x ∈ B, ‖x - x₀‖ ≤ (m : ℝ) * (R_top + M_low)) → S.card ≤ m)
    {l : List (Finset (Fin d → ℝ))} (hl : l ≠ [])
    (hc : l.IsChain (BlockStep (ℱ_low ∪ ℱ_top))) (hnodup : l.Nodup)
    (hmem : ∀ B ∈ l, B ∈ ℱ_low ∪ ℱ_top) (hx_head : (l.head hl).Nonempty) :
    l.countP pTop ≤ m := by
  classical
  by_contra hgt; push Not at hgt
  obtain ⟨l₀, B₀, l_rem, rfl, hB₀_dec, hcnt_pre⟩ :=
    list_prefix_of_countP_ge pTop l 1 (by omega) (by omega)
  have hB₀_top : B₀ ∈ ℱ_top := (hpTop B₀).mp hB₀_dec
  have hsplit1 : (l₀ ++ B₀ :: l_rem).IsChain (BlockStep (ℱ_low ∪ ℱ_top)) := hc
  rw [List.isChain_split] at hsplit1
  have hc_tail := hsplit1.2
  have hnodup_tail : (B₀ :: l_rem).Nodup := hnodup.sublist (List.sublist_append_right l₀ _)
  have hmem_tail : ∀ B ∈ B₀ :: l_rem, B ∈ ℱ_low ∪ ℱ_top := fun B hB ↦ hmem B (by simp [hB])
  have hcnt_tail : (B₀ :: l_rem).countP pTop ≥ m + 1 := by
    have hcnt0 : l₀.countP pTop = 0 := by
      rw [List.countP_append, List.countP_cons, hB₀_dec] at hcnt_pre
      simp only [List.countP_nil, ↓reduceIte, zero_add] at hcnt_pre; omega
    rw [List.countP_append] at hgt; omega
  have hB₀_ne : B₀.Nonempty := by
    cases l₀ with
    | nil => simpa using hx_head
    | cons A t =>
        obtain ⟨z, hz⟩ := (hsplit1.1.rel_getLast_head_of_append (by simp) (by simp)).2.2
        exact ⟨z, (Finset.mem_inter.mp hz).2⟩
  cases m with
  | zero =>
      obtain ⟨x₀, hx₀⟩ := hB₀_ne
      have hcard := hMult x₀ {B₀} (by simp [hB₀_top]) fun B hB ↦ by
        simp only [Finset.mem_singleton] at hB; subst hB; exact ⟨x₀, hx₀, by simp⟩
      simp at hcard
  | succ m' =>
      obtain ⟨l_seg, B_m, l_end, htail_eq, hBm_dec, hcnt_seg⟩ :=
        list_prefix_of_countP_ge pTop (B₀ :: l_rem) (m' + 2) (by omega) hcnt_tail
      have hl_rem_ne : l_rem ≠ [] := fun hnil ↦ by
        rw [hnil] at hcnt_tail
        simp only [List.countP_cons, hB₀_dec, ↓reduceIte, List.countP_nil, zero_add] at hcnt_tail
        omega
      obtain ⟨B₁, l_rem_tail, rfl⟩ := List.exists_cons_of_ne_nil hl_rem_ne
      have hstep01 : BlockStep (ℱ_low ∪ ℱ_top) B₀ B₁ := by
        rw [List.isChain_cons_cons] at hc_tail; exact hc_tail.1
      obtain ⟨x₀, hx₀_inter⟩ := hstep01.2.2
      have hx₀_B₀ : x₀ ∈ B₀ := (Finset.mem_inter.mp hx₀_inter).1
      have hx₀_B₁ : x₀ ∈ B₁ := (Finset.mem_inter.mp hx₀_inter).2
      let pref : List (Finset (Fin d → ℝ)) := l_seg ++ [B_m]
      have hpref_sub : List.Sublist pref (B₀ :: B₁ :: l_rem_tail) := by rw [htail_eq]; simp [pref]
      let S : Finset (Finset (Fin d → ℝ)) := (pref.filter pTop).toFinset
      have hS_sub : (S : Set (Finset (Fin d → ℝ))) ⊆ ℱ_top := fun C hC ↦ by
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, S] at hC
        exact (hpTop C).mp hC.2
      have hS_card : S.card = m' + 2 := by
        dsimp only [S]
        rw [List.toFinset_card_of_nodup ((hnodup_tail.sublist hpref_sub).filter _),
          List.countP_eq_length_filter.symm]
        exact hcnt_seg
      have hS_near : ∀ C ∈ S, ∃ x ∈ C, ‖x - x₀‖ ≤ ((m' + 1 : ℕ) : ℝ) * (R_top + M_low) := by
        intro C hC
        simp only [List.mem_toFinset, List.mem_filter, S] at hC
        rcases hC with ⟨hC_pref, hC_dec⟩
        have hC_top : C ∈ ℱ_top := (hpTop C).mp hC_dec
        by_cases hCB₀ : C = B₀
        · subst hCB₀
          have h0 : 0 ≤ ((m' + 1 : ℕ) : ℝ) * (R_top + M_low) := by positivity
          exact ⟨x₀, hx₀_B₀, by simpa using h0⟩
        · obtain ⟨p₁, p₂, hp_eq⟩ := List.mem_iff_append.mp hC_pref
          have hhead_pref : pref.head (by simp [pref]) = B₀ := by
            cases l_seg with
            | nil =>
                have hcnt_nil : ([B_m] : List _).countP pTop = m' + 2 := by simpa using hcnt_seg
                simp only [List.countP_cons, hBm_dec, ↓reduceIte, List.countP_nil,
                  zero_add] at hcnt_nil
                omega
            | cons A t =>
                simp only [List.cons_append, List.cons.injEq] at htail_eq
                simp [pref, htail_eq.1]
          have hp₁_ne : p₁ ≠ [] := fun hnil ↦ by
            subst hnil
            have hC_eq : C = pref.head (by simp [pref]) := by
              have : pref = C :: p₂ := by simpa using hp_eq
              simp [this]
            exact hCB₀ (hC_eq.trans hhead_pref)
          obtain ⟨r₁, rfl⟩ : ∃ r₁, p₁ = B₀ :: r₁ := by
            cases p₁ with
            | nil => exact absurd rfl hp₁_ne
            | cons A r₁ =>
                have : pref = A :: r₁ ++ C :: p₂ := hp_eq
                exact ⟨r₁, by rw [show A = pref.head (by simp [pref]) by simp [this], hhead_pref]⟩
          cases r₁ with
          | nil =>
              have h1 : B₀ :: C :: p₂ = pref := hp_eq.symm
              have h2 : pref ++ l_end = B₀ :: B₁ :: l_rem_tail := by
                simpa [pref, List.append_assoc] using htail_eq.symm
              rw [← h1] at h2; simp only [List.cons_append, List.cons.injEq] at h2
              have h0 : 0 ≤ ((m' + 1 : ℕ) : ℝ) * (R_top + M_low) := by positivity
              exact ⟨x₀, h2.2.1 ▸ hx₀_B₁, by simpa using h0⟩
          | cons A₁ q₁ =>
              have h_eq_full :
                  B₀ :: A₁ :: (q₁ ++ [C] ++ (p₂ ++ l_end)) = B₀ :: B₁ :: l_rem_tail := by
                have h1 : B₀ :: A₁ :: q₁ ++ C :: p₂ = pref := hp_eq.symm
                have h2 : pref ++ l_end = B₀ :: B₁ :: l_rem_tail := by
                  simpa [pref, List.append_assoc] using htail_eq.symm
                rw [← h1] at h2; simpa [List.append_assoc, List.cons_append] using h2
              have hA₁ : A₁ = B₁ := by simp only [List.cons.injEq] at h_eq_full; exact h_eq_full.2.1
              subst hA₁
              have hc_full : (B₀ :: A₁ :: (q₁ ++ [C] ++ (p₂ ++ l_end))).IsChain
                  (BlockStep (ℱ_low ∪ ℱ_top)) := by rwa [h_eq_full]
              have hmem_full : ∀ D ∈ B₀ :: A₁ :: (q₁ ++ [C] ++ (p₂ ++ l_end)),
                  D ∈ ℱ_low ∪ ℱ_top := fun D hD ↦ by rw [h_eq_full] at hD; exact hmem_tail D hD
              have hcnt_sub : (B₀ :: A₁ :: (q₁ ++ [C])).countP pTop ≤ (m' + 1) + 1 := by
                have hpref_eq : pref = (B₀ :: A₁ :: (q₁ ++ [C])) ++ p₂ := by
                  simpa [List.append_assoc, List.cons_append] using hp_eq
                have hcnt_le_pref : (B₀ :: A₁ :: (q₁ ++ [C])).countP pTop ≤ pref.countP pTop := by
                  rw [hpref_eq, List.countP_append]; omega
                have hpref_cnt : pref.countP pTop = m' + 2 := hcnt_seg; omega
              exact chain_exit_to_entry_uniform pTop hpTop hR hM hDiam hIH hB₀_top hC_top
                hc_full hmem_full hx₀_B₁ hcnt_sub
      have hcard_le := hMult x₀ S hS_sub hS_near; omega

/-- Inductive multi-scale cluster diameter bound: along any `BlockReachable` chain in
`⋃ t ∈ Finset.Icc 1 s, ℱ t`, points in the endpoints are within distance `M s`. -/
theorem blockCluster_diam_le (ℱ : ℕ → Set (Finset (Fin d → ℝ))) (R M : ℕ → ℝ) (m : ℕ)
    (hR_nonneg : ∀ t, 0 ≤ R t) (hM_nonneg : ∀ t, 0 ≤ M t) :
    ∀ s : ℕ,
      (∀ t, 1 ≤ t → t ≤ s → ∀ B ∈ ℱ t, ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≤ R t) →
      (∀ t, 1 ≤ t → t ≤ s → ∀ x₀ : Fin d → ℝ, ∀ S : Finset (Finset (Fin d → ℝ)),
        (S : Set (Finset (Fin d → ℝ))) ⊆ ℱ t →
        (∀ B ∈ S, ∃ x ∈ B, ‖x - x₀‖ ≤ (m : ℝ) * (R t + M (t - 1))) → S.card ≤ m) →
      (∀ t, 1 ≤ t → t ≤ s → (m : ℝ) * R t + ((m + 1 : ℕ) : ℝ) * M (t - 1) ≤ M t) →
      ∀ B₁ B₂ : Finset (Fin d → ℝ),
        B₁ ∈ (⋃ t ∈ Finset.Icc 1 s, ℱ t) →
        BlockReachable (⋃ t ∈ Finset.Icc 1 s, ℱ t) B₁ B₂ →
        ∀ x ∈ B₁, ∀ y ∈ B₂, ‖x - y‖ ≤ M s := by
  classical
  intro s; induction s with
  | zero =>
      intro _ _ _ B₁ _ hB₁ _ _ _ _ _
      simp only [Set.mem_iUnion, Finset.mem_Icc] at hB₁
      rcases hB₁ with ⟨t, ⟨ht1, ht0⟩, _⟩; omega
  | succ s ih =>
      intro hDiam hMult hRec B₁ B₂ hB₁ hReach x hx y hy
      have hIH := ih (fun t ht1 hts ↦ hDiam t ht1 (by omega))
        (fun t ht1 hts ↦ hMult t ht1 (by omega)) (fun t ht1 hts ↦ hRec t ht1 (by omega))
      have hUnion_eq : (⋃ t ∈ Finset.Icc 1 (s + 1), ℱ t) =
          (⋃ t ∈ Finset.Icc 1 s, ℱ t) ∪ ℱ (s + 1) := by
        ext B; simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_union]
        exact ⟨fun ⟨t, ⟨ht1, hts⟩, hBt⟩ ↦ (Nat.lt_or_eq_of_le hts).elim
          (fun hlt ↦ Or.inl ⟨t, ⟨ht1, by omega⟩, hBt⟩) (fun h ↦ Or.inr (h ▸ hBt)),
          fun h ↦ h.elim (fun ⟨t, ⟨ht1, hts⟩, hBt⟩ ↦ ⟨t, ⟨ht1, by omega⟩, hBt⟩)
            (fun hBs ↦ ⟨s + 1, ⟨by omega, le_rfl⟩, hBs⟩)⟩
      rw [hUnion_eq] at hB₁ hReach
      obtain ⟨l, hl, hc, hh, hg, hnodup, hmem⟩ := exists_min_chain_of_blockReachable hB₁ hReach
      let ℱ_top : Set (Finset (Fin d → ℝ)) := ℱ (s + 1)
      let pTop : Finset (Fin d → ℝ) → Bool := fun B ↦ decide (B ∈ ℱ_top)
      have hpTop : ∀ B, pTop B = true ↔ B ∈ ℱ_top := fun B ↦ by simp [pTop]
      have hDiam_top := hDiam (s + 1) (by omega) le_rfl
      have hcnt_le : l.countP pTop ≤ m :=
        chain_head_exit_point pTop hpTop (hR_nonneg (s + 1)) (hM_nonneg s) hDiam_top hIH m
          (by simpa [Nat.add_sub_cancel] using hMult (s + 1) (by omega) le_rfl)
          hl hc hnodup hmem ⟨x, hh ▸ hx⟩
      have hbd := blockChain_top_bound pTop hpTop (hR_nonneg (s + 1)) (hM_nonneg s)
        hDiam_top hIH m l hl hc hcnt_le hmem x (hh ▸ hx) y (hg ▸ hy)
      have hrec_top := hRec (s + 1) (by omega) le_rfl
      simp only [Nat.add_sub_cancel] at hrec_top
      exact hbd.trans hrec_top

end BlockCluster

/-! ### 2. Lattice-set cluster enlargement on `shiftedLattice L` -/

section EnlargeLatticeSet

variable {d : ℕ}

/-- All points of `shiftedLattice L` within closed `ℓ^∞` ball of radius `r` around `c` form a
finite `Finset (Fin d → ℝ)`. -/
noncomputable def shiftedLatticeBallFinset (L : Fin d → ℤ) (c : Fin d → ℝ) (r : ℝ) :
    Finset (Fin d → ℝ) :=
  ((finite_latticeBox (r + 1) (c - fun i ↦ (L i : ℝ) / 2)).toFinset).image
    fun m : Fin d → ℤ ↦ (fun i ↦ (m i : ℝ)) + (fun i ↦ (L i : ℝ) / 2)

theorem shiftedLatticeBallFinset_def (L : Fin d → ℤ) (c : Fin d → ℝ) (r : ℝ) :
    shiftedLatticeBallFinset L c r =
      ((finite_latticeBox (r + 1) (c - fun i ↦ (L i : ℝ) / 2)).toFinset).image
        fun m : Fin d → ℤ ↦ (fun i ↦ (m i : ℝ)) + (fun i ↦ (L i : ℝ) / 2) := by rfl

private lemma mem_shiftedLatticeBallFinset_of_le {L : Fin d → ℤ} {c x : Fin d → ℝ} {r : ℝ}
    (hxL : x ∈ shiftedLattice L) (hx : ‖x - c‖ ≤ r) :
    x ∈ shiftedLatticeBallFinset L c r := by
  obtain ⟨m, rfl⟩ := mem_shiftedLattice.mp hxL
  refine Finset.mem_image.mpr ⟨m, ?_, rfl⟩
  rw [Set.Finite.mem_toFinset, mem_latticeBox_iff]
  have hsub : (fun i ↦ (m i : ℝ)) - (c - fun i ↦ (L i : ℝ) / 2) =
      ((fun i ↦ (m i : ℝ)) + (fun i ↦ (L i : ℝ) / 2)) - c := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [hsub]; linarith

/-- Finite cluster enlargement of a finite set `S ⊆ ℝ^d` under a block family `ℱ` on
`shiftedLattice L` whose reachable clusters have diameter bounded by `M`. -/
noncomputable def enlargeLatticeSet (S : Finset (Fin d → ℝ)) (L : Fin d → ℤ)
    (ℱ : Set (Finset (Fin d → ℝ))) (M : ℝ) : Finset (Fin d → ℝ) :=
  let _ : DecidablePred (fun x ↦
    ∃ B₁ ∈ ℱ, ∃ B₂ ∈ ℱ, (S ∩ B₁).Nonempty ∧ BlockReachable ℱ B₁ B₂ ∧ x ∈ B₂) :=
    Classical.decPred _
  S ∪ (S.biUnion fun y ↦ shiftedLatticeBallFinset L y M).filter
    fun x ↦ ∃ B₁ ∈ ℱ, ∃ B₂ ∈ ℱ, (S ∩ B₁).Nonempty ∧ BlockReachable ℱ B₁ B₂ ∧ x ∈ B₂

theorem enlargeLatticeSet_def (S : Finset (Fin d → ℝ)) (L : Fin d → ℤ)
    (ℱ : Set (Finset (Fin d → ℝ))) (M : ℝ) :
    enlargeLatticeSet S L ℱ M =
      let _ : DecidablePred (fun x ↦
        ∃ B₁ ∈ ℱ, ∃ B₂ ∈ ℱ, (S ∩ B₁).Nonempty ∧ BlockReachable ℱ B₁ B₂ ∧ x ∈ B₂) :=
        Classical.decPred _
      S ∪ (S.biUnion fun y ↦ shiftedLatticeBallFinset L y M).filter
        fun x ↦ ∃ B₁ ∈ ℱ, ∃ B₂ ∈ ℱ, (S ∩ B₁).Nonempty ∧ BlockReachable ℱ B₁ B₂ ∧ x ∈ B₂ := by
  rfl

/-- Membership characterization for `enlargeLatticeSet` when all blocks in `ℱ` lie in
`shiftedLattice L` and reachable pairs stay within distance `M`. -/
theorem mem_enlargeLatticeSet {S : Finset (Fin d → ℝ)} {L : Fin d → ℤ}
    {ℱ : Set (Finset (Fin d → ℝ))} {M : ℝ}
    (hℱ : ∀ B ∈ ℱ, (B : Set (Fin d → ℝ)) ⊆ shiftedLattice L)
    (hDiam : ∀ B₁ B₂, B₁ ∈ ℱ → BlockReachable ℱ B₁ B₂ → ∀ x ∈ B₁, ∀ y ∈ B₂, ‖x - y‖ ≤ M)
    {x : Fin d → ℝ} :
    x ∈ enlargeLatticeSet S L ℱ M ↔
      x ∈ S ∨ ∃ B₁ ∈ ℱ, ∃ B₂ ∈ ℱ, (S ∩ B₁).Nonempty ∧ BlockReachable ℱ B₁ B₂ ∧ x ∈ B₂ := by
  rw [enlargeLatticeSet_def]
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro (hxS | ⟨_, h⟩)
    · exact Or.inl hxS
    · exact Or.inr h
  · rintro (hxS | ⟨B₁, hB₁, B₂, hB₂, ⟨y, hy⟩, hreach, hxB₂⟩)
    · exact Or.inl hxS
    · right; rw [Finset.mem_inter] at hy
      refine ⟨⟨y, hy.1, mem_shiftedLatticeBallFinset_of_le (hℱ B₂ hB₂ hxB₂) ?_⟩,
        B₁, hB₁, B₂, hB₂, ⟨y, Finset.mem_inter.mpr hy⟩, hreach, hxB₂⟩
      rw [norm_sub_rev]; exact hDiam B₁ B₂ hB₁ hreach y hy.2 x hxB₂

/-- `S` is contained in its cluster enlargement `enlargeLatticeSet S L ℱ M`. -/
theorem subset_enlargeLatticeSet (S : Finset (Fin d → ℝ)) (L : Fin d → ℤ)
    (ℱ : Set (Finset (Fin d → ℝ))) (M : ℝ) :
    S ⊆ enlargeLatticeSet S L ℱ M := fun _ hx ↦ by
  rw [enlargeLatticeSet_def]; exact Finset.mem_union_left _ hx

/-- If `S` and every block in `ℱ` lie in `shiftedLattice L`, then so does `enlargeLatticeSet`. -/
theorem enlargeLatticeSet_subset_shiftedLattice {S : Finset (Fin d → ℝ)} {L : Fin d → ℤ}
    {ℱ : Set (Finset (Fin d → ℝ))} {M : ℝ}
    (hS : (S : Set (Fin d → ℝ)) ⊆ shiftedLattice L)
    (hℱ : ∀ B ∈ ℱ, (B : Set (Fin d → ℝ)) ⊆ shiftedLattice L) :
    (enlargeLatticeSet S L ℱ M : Set (Fin d → ℝ)) ⊆ shiftedLattice L := by
  classical
  intro x hx
  rw [Finset.mem_coe, enlargeLatticeSet_def, Finset.mem_union] at hx
  rcases hx with hxS | hxF
  · exact hS hxS
  · rcases (Finset.mem_filter.mp hxF).2 with ⟨_, _, B₂, hB₂, _, _, hxB₂⟩
    exact hℱ B₂ hB₂ hxB₂

/-- Every point in `enlargeLatticeSet S L ℱ M` lies within `M` of some point of `S`. -/
theorem enlargeLatticeSet_dist_le {S : Finset (Fin d → ℝ)} {L : Fin d → ℤ}
    {ℱ : Set (Finset (Fin d → ℝ))} {M : ℝ} (hM : 0 ≤ M)
    (hDiam : ∀ B₁ B₂, B₁ ∈ ℱ → BlockReachable ℱ B₁ B₂ → ∀ x ∈ B₁, ∀ y ∈ B₂, ‖x - y‖ ≤ M) :
    ∀ x ∈ enlargeLatticeSet S L ℱ M, ∃ y ∈ S, ‖x - y‖ ≤ M := by
  classical
  intro x hx
  rw [enlargeLatticeSet_def, Finset.mem_union] at hx
  rcases hx with hxS | hxF
  · exact ⟨x, hxS, by simpa using hM⟩
  · rcases (Finset.mem_filter.mp hxF).2 with ⟨B₁, hB₁, _, _, ⟨y, hy⟩, hreach, hxB₂⟩
    rw [Finset.mem_inter] at hy
    refine ⟨y, hy.1, ?_⟩
    rw [norm_sub_rev]; exact hDiam B₁ _ hB₁ hreach y hy.2 x hxB₂

/-- Closure of `enlargeLatticeSet S L ℱ M` under intersecting blocks in `ℱ`. -/
theorem enlargeLatticeSet_closed {S : Finset (Fin d → ℝ)} {L : Fin d → ℤ}
    {ℱ : Set (Finset (Fin d → ℝ))} {M : ℝ}
    (hℱ : ∀ B ∈ ℱ, (B : Set (Fin d → ℝ)) ⊆ shiftedLattice L)
    (hDiam : ∀ B₁ B₂, B₁ ∈ ℱ → BlockReachable ℱ B₁ B₂ → ∀ x ∈ B₁, ∀ y ∈ B₂, ‖x - y‖ ≤ M) :
    ∀ B ∈ ℱ, (enlargeLatticeSet S L ℱ M ∩ B).Nonempty → B ⊆ enlargeLatticeSet S L ℱ M := by
  intro B hB ⟨z, hz⟩
  rw [Finset.mem_inter] at hz
  have hz_enl := (mem_enlargeLatticeSet hℱ hDiam).mp hz.1
  intro x hxB
  rw [mem_enlargeLatticeSet hℱ hDiam]
  rcases hz_enl with hzS | ⟨B₁, hB₁, B₂, hB₂, hSB₁, hreach, hzB₂⟩
  · exact Or.inr ⟨B, hB, B, hB, ⟨z, Finset.mem_inter.mpr ⟨hzS, hz.2⟩⟩,
      blockReachable_refl ℱ B, hxB⟩
  · have hstep : BlockStep ℱ B₂ B := ⟨hB₂, hB, ⟨z, Finset.mem_inter.mpr ⟨hzB₂, hz.2⟩⟩⟩
    exact Or.inr ⟨B₁, hB₁, B, hB, hSB₁,
      blockReachable_trans hreach (Relation.ReflTransGen.single hstep), hxB⟩

private lemma blockReachable_image_neg {ℱ : Set (Finset (Fin d → ℝ))}
    (hℱ_symm : ∀ B ∈ ℱ, B.image Neg.neg ∈ ℱ) {B₁ B₂ : Finset (Fin d → ℝ)}
    (hreach : BlockReachable ℱ B₁ B₂) :
    BlockReachable ℱ (B₁.image Neg.neg) (B₂.image Neg.neg) := by
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | @tail C D _ hCD ih =>
      refine Relation.ReflTransGen.tail ih ⟨hℱ_symm C hCD.1, hℱ_symm D hCD.2.1, ?_⟩
      obtain ⟨w, hw⟩ := hCD.2.2; rw [Finset.mem_inter] at hw
      exact ⟨-w, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨w, hw.1, rfl⟩,
        Finset.mem_image.mpr ⟨w, hw.2, rfl⟩⟩⟩

/-- Origin-symmetry preservation for `enlargeLatticeSet`. -/
theorem enlargeLatticeSet_symm {S : Finset (Fin d → ℝ)} {L : Fin d → ℤ}
    {ℱ : Set (Finset (Fin d → ℝ))} {M : ℝ}
    (hℱ : ∀ B ∈ ℱ, (B : Set (Fin d → ℝ)) ⊆ shiftedLattice L)
    (hDiam : ∀ B₁ B₂, B₁ ∈ ℱ → BlockReachable ℱ B₁ B₂ → ∀ x ∈ B₁, ∀ y ∈ B₂, ‖x - y‖ ≤ M)
    (hS_symm : ∀ x, x ∈ S ↔ -x ∈ S)
    (hℱ_symm : ∀ B ∈ ℱ, B.image Neg.neg ∈ ℱ) :
    ∀ x, x ∈ enlargeLatticeSet S L ℱ M ↔ -x ∈ enlargeLatticeSet S L ℱ M := by
  have himp : ∀ x, x ∈ enlargeLatticeSet S L ℱ M → -x ∈ enlargeLatticeSet S L ℱ M := by
    intro x hx
    rw [mem_enlargeLatticeSet hℱ hDiam] at hx ⊢
    rcases hx with hxS | ⟨B₁, hB₁, B₂, hB₂, ⟨y, hy⟩, hreach, hxB₂⟩
    · exact Or.inl ((hS_symm x).mp hxS)
    · rw [Finset.mem_inter] at hy
      exact Or.inr ⟨B₁.image Neg.neg, hℱ_symm B₁ hB₁, B₂.image Neg.neg, hℱ_symm B₂ hB₂,
        ⟨-y, Finset.mem_inter.mpr ⟨(hS_symm y).mp hy.1, Finset.mem_image.mpr ⟨y, hy.2, rfl⟩⟩⟩,
        blockReachable_image_neg hℱ_symm hreach, Finset.mem_image.mpr ⟨x, hxB₂, rfl⟩⟩
  intro x
  exact ⟨himp x, fun hneg ↦ by simpa using himp (-x) hneg⟩

end EnlargeLatticeSet

/-! ### 3. Diophantine local multiplicity & integer-lattice enlargement -/

section DiophantineMultiplicity

variable {d : ℕ}

private lemma norm_intCast_fn_eq {k : Fin d → ℤ} : ‖(fun i ↦ (k i : ℝ))‖ = ‖k‖ := by
  simp only [Pi.norm_def]; congr 1

/-- Diophantine local multiplicity lemma: within any `W`-ball around `x₀`, at most `m` blocks of
the form `B_of c` (radius `r` around `c ∈ Centers ⊆ shiftedLattice L`) can appear when each center
resonates within `η` of one of `m` targets and `2 * η * (2 * (W + r)) ^ τ ≤ γ`. -/
theorem card_blocks_near_le_of_diophantine {τ γ : ℝ} (hτ : 0 < τ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) (L : Fin d → ℤ)
    (m : ℕ) (targets : Fin m → ℂ) {η r W : ℝ} (hη : 0 < η)
    (B_of : (Fin d → ℝ) → Finset (Fin d → ℝ))
    (Centers : Set (Fin d → ℝ))
    (hCenters_lat : Centers ⊆ shiftedLattice L)
    (hCenters_res : ∀ c ∈ Centers, ∃ j : Fin m,
      torusComplexNorm ((realDotOmega c ω : ℂ) - targets j) < η)
    (hB_rad : ∀ c ∈ Centers, ∀ x ∈ B_of c, ‖x - c‖ ≤ r)
    (hGap : 2 * η * (2 * (W + r)) ^ τ ≤ γ)
    (x₀ : Fin d → ℝ) (S : Finset (Finset (Fin d → ℝ)))
    (hS_sub : (S : Set (Finset (Fin d → ℝ))) ⊆ B_of '' Centers)
    (hS_near : ∀ B ∈ S, ∃ x ∈ B, ‖x - x₀‖ ≤ W) :
    S.card ≤ m := by
  classical
  have hEx : ∀ B : S, ∃ c ∈ Centers, B_of c = B.1 ∧ ∃ j : Fin m,
      torusComplexNorm ((realDotOmega c ω : ℂ) - targets j) < η := fun ⟨_, hB⟩ ↦ by
    obtain ⟨c, hcC, hBc⟩ := hS_sub hB
    obtain ⟨j, hj⟩ := hCenters_res c hcC
    exact ⟨c, hcC, hBc, j, hj⟩
  let c_fn : S → Fin d → ℝ := fun B ↦ Classical.choose (hEx B)
  have hc_mem : ∀ B : S, c_fn B ∈ Centers := fun B ↦ (Classical.choose_spec (hEx B)).1
  have hBc_eq : ∀ B : S, B_of (c_fn B) = B.1 := fun B ↦ (Classical.choose_spec (hEx B)).2.1
  let j_fn : S → Fin m := fun B ↦ Classical.choose (Classical.choose_spec (hEx B)).2.2
  have hj_res : ∀ B : S, torusComplexNorm ((realDotOmega (c_fn B) ω : ℂ) - targets (j_fn B)) < η :=
    fun B ↦ Classical.choose_spec (Classical.choose_spec (hEx B)).2.2
  have hj_inj : Function.Injective j_fn := by
    intro B₁ B₂ hjeq
    by_contra hne
    have hc_ne : c_fn B₁ ≠ c_fn B₂ := fun heq ↦
      hne (Subtype.ext (by rw [← hBc_eq B₁, ← hBc_eq B₂, heq]))
    obtain ⟨x₁, hx₁_B₁, hx₁_near⟩ := hS_near B₁.1 B₁.2
    obtain ⟨x₂, hx₂_B₂, hx₂_near⟩ := hS_near B₂.1 B₂.2
    have hx₁_c₁ := hB_rad _ (hc_mem B₁) x₁ (by rw [hBc_eq B₁]; exact hx₁_B₁)
    have hx₂_c₂ := hB_rad _ (hc_mem B₂) x₂ (by rw [hBc_eq B₂]; exact hx₂_B₂)
    have hdist_c : ‖c_fn B₁ - c_fn B₂‖ ≤ 2 * (W + r) := by
      calc ‖c_fn B₁ - c_fn B₂‖
          = ‖(c_fn B₁ - x₁) + (x₁ - x₀) + ((x₀ - x₂) + (x₂ - c_fn B₂))‖ := by abel_nf
        _ ≤ ‖(c_fn B₁ - x₁) + (x₁ - x₀)‖ + ‖(x₀ - x₂) + (x₂ - c_fn B₂)‖ := norm_add_le _ _
        _ ≤ (‖c_fn B₁ - x₁‖ + ‖x₁ - x₀‖) + (‖x₀ - x₂‖ + ‖x₂ - c_fn B₂‖) := by
            gcongr
            · exact norm_add_le _ _
            · exact norm_add_le _ _
        _ = (‖x₁ - c_fn B₁‖ + ‖x₁ - x₀‖) + (‖x₂ - x₀‖ + ‖x₂ - c_fn B₂‖) := by
            rw [norm_sub_rev (c_fn B₁) x₁, norm_sub_rev x₀ x₂]
        _ ≤ (r + W) + (W + r) := by gcongr
        _ = 2 * (W + r) := by ring
    obtain ⟨m₁, hm₁⟩ := mem_shiftedLattice.mp (hCenters_lat (hc_mem B₁))
    obtain ⟨m₂, hm₂⟩ := mem_shiftedLattice.mp (hCenters_lat (hc_mem B₂))
    let k : Fin d → ℤ := m₁ - m₂
    have hk_ne : k ≠ 0 := fun hk0 ↦ hc_ne (by rw [hm₁, hm₂, sub_eq_zero.mp hk0])
    have hc_diff_eq : c_fn B₁ - c_fn B₂ = fun i ↦ (k i : ℝ) := by
      rw [hm₁, hm₂]; ext i; simp only [k, Pi.sub_apply, Pi.add_apply, Int.cast_sub]; ring
    have hnorm_k_le : ‖k‖ ≤ 2 * (W + r) := by rw [← norm_intCast_fn_eq, ← hc_diff_eq]; exact hdist_c
    have hnorm_k_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk_ne
    have hpow_le := Real.rpow_le_rpow hnorm_k_pos.le hnorm_k_le hτ.le
    have hdio := (isDiophantine_def τ γ ω).mp hω |>.2 k hk_ne
    have hdot_eq : (dotOmega k ω : ℂ) =
        ((realDotOmega (c_fn B₁) ω : ℂ) - targets (j_fn B₁)) -
          ((realDotOmega (c_fn B₂) ω : ℂ) - targets (j_fn B₂)) := by
      rw [hjeq, ← realDotOmega_intCast, ← hc_diff_eq, realDotOmega_sub]; push_cast; ring
    have htorus_lt : torusRealNorm (dotOmega k ω) < 2 * η := by
      rw [← torusComplexNorm_ofReal, hdot_eq]
      exact (torusComplexNorm_sub_le _ _).trans_lt (by linarith [hj_res B₁, hj_res B₂])
    have hgamma_lt : γ < 2 * η * (2 * (W + r)) ^ τ := by
      have h1 : γ ≤ torusRealNorm (dotOmega k ω) * ‖k‖ ^ τ := by
        rwa [div_le_iff₀ (Real.rpow_pos_of_pos hnorm_k_pos τ)] at hdio
      have h2 := mul_lt_mul_of_pos_right htorus_lt (Real.rpow_pos_of_pos hnorm_k_pos τ)
      have h3 := mul_le_mul_of_nonneg_left hpow_le (mul_pos two_pos hη).le
      linarith
    linarith
  simpa using Fintype.card_le_of_injective j_fn hj_inj

/-- Canonical embedding of `ℤ^d` into `ℝ^d`. -/
def intToReal (k : Fin d → ℤ) : Fin d → ℝ := fun i ↦ (k i : ℝ)

theorem intToReal_def (k : Fin d → ℤ) : intToReal k = fun i ↦ (k i : ℝ) := by rfl

@[simp, grind =] theorem intToReal_apply (k : Fin d → ℤ) (i : Fin d) :
    intToReal k i = (k i : ℝ) := by rw [intToReal_def]

/-- Injectivity of `intToReal`. -/
theorem intToReal_injective : Function.Injective (intToReal (d := d)) := fun _ _ h ↦ by
  ext i; exact Int.cast_injective (congrFun h i)

@[simp, grind =] theorem norm_intToReal_sub (k₁ k₂ : Fin d → ℤ) :
    ‖intToReal k₁ - intToReal k₂‖ = ‖k₁ - k₂‖ := by
  rw [show intToReal k₁ - intToReal k₂ = fun i ↦ ((k₁ - k₂) i : ℝ) by
    ext i; simp only [intToReal_apply, Pi.sub_apply, Int.cast_sub]]
  exact norm_intCast_fn_eq

/-- Every integer lattice vector embeds into `shiftedLattice 0`. -/
theorem intToReal_mem_shiftedLattice_zero (k : Fin d → ℤ) :
    intToReal k ∈ shiftedLattice (0 : Fin d → ℤ) :=
  mem_shiftedLattice.mpr ⟨k, by ext i; simp [intToReal]⟩

/-- Integer-lattice enlargement corollary on `Finset (Fin d → ℤ)` via `intToReal`. -/
theorem enlargeIntegerFinset (Λ : Finset (Fin d → ℤ))
    (ℱ : Set (Finset (Fin d → ℝ))) (M : ℝ) (hM : 0 ≤ M)
    (hℱ : ∀ B ∈ ℱ, (B : Set (Fin d → ℝ)) ⊆ shiftedLattice (0 : Fin d → ℤ))
    (hDiam : ∀ B₁ B₂, B₁ ∈ ℱ → BlockReachable ℱ B₁ B₂ → ∀ x ∈ B₁, ∀ y ∈ B₂, ‖x - y‖ ≤ M) :
    ∃ Λtilde : Finset (Fin d → ℤ),
      Λ ⊆ Λtilde ∧
      (∀ k ∈ Λtilde, ∃ l ∈ Λ, ‖k - l‖ ≤ M) ∧
      (∀ B ∈ ℱ, (Λtilde.image intToReal ∩ B).Nonempty → B ⊆ Λtilde.image intToReal) := by
  classical
  let E : Finset (Fin d → ℝ) := enlargeLatticeSet (Λ.image intToReal) 0 ℱ M
  have hE_lat : (E : Set (Fin d → ℝ)) ⊆ shiftedLattice (0 : Fin d → ℤ) :=
    enlargeLatticeSet_subset_shiftedLattice (fun x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_image] at hx; obtain ⟨k, _, rfl⟩ := hx
      exact intToReal_mem_shiftedLattice_zero k) hℱ
  have hE_int : ∀ x ∈ E, ∃ k : Fin d → ℤ, intToReal k = x := fun x hx ↦ by
    obtain ⟨k, hk⟩ := mem_shiftedLattice.mp (hE_lat hx)
    exact ⟨k, by ext i; simp [intToReal, hk]⟩
  let Λtilde : Finset (Fin d → ℤ) := E.attach.image fun x ↦ Classical.choose (hE_int x.1 x.2)
  have himage_eq : Λtilde.image intToReal = E := by
    ext x
    simp only [Finset.mem_image, Λtilde, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨k, ⟨y, hy, rfl⟩, rfl⟩
      rwa [Classical.choose_spec (hE_int y hy)]
    · intro hx
      refine ⟨Classical.choose (hE_int x hx), ⟨x, hx, rfl⟩, Classical.choose_spec (hE_int x hx)⟩
  refine ⟨Λtilde, fun k hk ↦ ?_, fun k hk ↦ ?_, fun B hB hne ↦ ?_⟩
  · have hmemE : intToReal k ∈ E :=
      subset_enlargeLatticeSet (Λ.image intToReal) 0 ℱ M (Finset.mem_image_of_mem _ hk)
    rw [← himage_eq, Finset.mem_image] at hmemE
    obtain ⟨k', hk', heq⟩ := hmemE; rwa [intToReal_injective heq] at hk'
  · have hmemE : intToReal k ∈ E := himage_eq ▸ Finset.mem_image_of_mem _ hk
    obtain ⟨y, hy, _⟩ := enlargeLatticeSet_dist_le hM hDiam (intToReal k) hmemE
    rw [Finset.mem_image] at hy; obtain ⟨l, hl, rfl⟩ := hy
    exact ⟨l, hl, by rwa [← norm_intToReal_sub]⟩
  · rw [himage_eq] at hne ⊢; exact enlargeLatticeSet_closed hℱ hDiam B hB hne

end DiophantineMultiplicity

/-! ### 4. Top-down nested enlargement for pairwise-disjoint block hierarchies -/

section NestedEnlargement

variable {d : ℕ}

private lemma enlargeOneScale (Λ : Finset (Fin d → ℤ)) (ℬ : Set (Finset (Fin d → ℤ)))
    (D : ℝ) (hD : 0 ≤ D)
    (hDiam : ∀ B ∈ ℬ, ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≤ D)
    (hDisj : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ → Disjoint B₁ B₂) :
    ∃ Λ' : Finset (Fin d → ℤ),
      Λ ⊆ Λ' ∧
      (∀ x ∈ Λ', ∃ y ∈ Λ, ‖x - y‖ ≤ D) ∧
      (∀ B ∈ ℬ, (Λ' ∩ B).Nonempty → B ⊆ Λ') ∧
      (∀ x ∈ Λ', x ∈ Λ ∨ ∃ B ∈ ℬ, (Λ ∩ B).Nonempty ∧ x ∈ B) := by
  classical
  have hUnique : ∀ y ∈ Λ, (∃ B ∈ ℬ, y ∈ B) →
      ∃ B ∈ ℬ, y ∈ B ∧ ∀ B' ∈ ℬ, y ∈ B' → B' = B := fun y _ ⟨B, hB, hyB⟩ ↦
    ⟨B, hB, hyB, fun B' hB' hyB' ↦ by_contra fun hne ↦
      Finset.disjoint_left.mp (hDisj B' hB' B hB hne) hyB' hyB⟩
  let hitSet : Finset (Fin d → ℤ) := Λ.filter fun y ↦ ∃ B ∈ ℬ, y ∈ B
  have hhitSet_ex : ∀ y : hitSet, ∃ B ∈ ℬ, y.1 ∈ B ∧ ∀ B' ∈ ℬ, y.1 ∈ B' → B' = B :=
    fun ⟨y, hy⟩ ↦ hUnique y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
  let hitBlocks : Finset (Finset (Fin d → ℤ)) :=
    hitSet.attach.image fun y ↦ Classical.choose (hhitSet_ex y)
  have hhit_mem : ∀ B ∈ hitBlocks, B ∈ ℬ ∧ (Λ ∩ B).Nonempty := fun B hB ↦ by
    simp only [hitBlocks, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hB
    obtain ⟨y, hyf, rfl⟩ := hB
    have hspec := Classical.choose_spec (hhitSet_ex ⟨y, hyf⟩)
    exact ⟨hspec.1, ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hyf).1, hspec.2.1⟩⟩⟩
  have hhit_all : ∀ B ∈ ℬ, (Λ ∩ B).Nonempty → B ∈ hitBlocks := fun B hB ⟨y, hy⟩ ↦ by
    rw [Finset.mem_inter] at hy
    have hyf : y ∈ hitSet := Finset.mem_filter.mpr ⟨hy.1, ⟨B, hB, hy.2⟩⟩
    exact Finset.mem_image.mpr ⟨⟨y, hyf⟩, Finset.mem_attach _ _,
      ((Classical.choose_spec (hhitSet_ex ⟨y, hyf⟩)).2.2 B hB hy.2).symm⟩
  let Λ' : Finset (Fin d → ℤ) := Λ ∪ hitBlocks.biUnion id
  refine ⟨Λ', Finset.subset_union_left, fun x hx ↦ ?_, fun B hB ⟨z, hz⟩ ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Finset.mem_union.mp hx with hxΛ | hxB
    · exact ⟨x, hxΛ, by simpa using hD⟩
    · obtain ⟨B, hBhit, hxB⟩ := Finset.mem_biUnion.mp hxB
      obtain ⟨hB, ⟨y, hy⟩⟩ := hhit_mem B hBhit; rw [Finset.mem_inter] at hy
      exact ⟨y, hy.1, hDiam B hB x hxB y hy.2⟩
  · rw [Finset.mem_inter, Finset.mem_union] at hz
    rcases hz.1 with hzΛ | hzU
    · exact Finset.Subset.trans (Finset.subset_biUnion_of_mem id (hhit_all B hB
        ⟨z, Finset.mem_inter.mpr ⟨hzΛ, hz.2⟩⟩)) Finset.subset_union_right
    · obtain ⟨B₁, hB₁hit, hzB₁⟩ := Finset.mem_biUnion.mp hzU
      have hEq : B₁ = B := by_contra fun hne ↦
        Finset.disjoint_left.mp (hDisj B₁ (hhit_mem B₁ hB₁hit).1 B hB hne) hzB₁ hz.2
      subst hEq
      exact Finset.Subset.trans (Finset.subset_biUnion_of_mem id hB₁hit) Finset.subset_union_right
  · rcases Finset.mem_union.mp hx with hxΛ | hxU
    · exact Or.inl hxΛ
    · obtain ⟨B, hBhit, hxB⟩ := Finset.mem_biUnion.mp hxU
      exact Or.inr ⟨B, (hhit_mem B hBhit).1, (hhit_mem B hBhit).2, hxB⟩

/-- Top-down nested enlargement for pairwise-disjoint nested block families `ℬ 1, ..., ℬ s` on
`Fin d → ℤ`. -/
theorem enlargeNestedFinset (s : ℕ) (Λ : Finset (Fin d → ℤ))
    (ℬ : ℕ → Set (Finset (Fin d → ℤ))) (D : ℕ → ℝ)
    (hD : ∀ t ∈ Finset.Icc 1 s, 0 ≤ D t)
    (hDiam : ∀ t ∈ Finset.Icc 1 s, ∀ B ∈ ℬ t, ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≤ D t)
    (hDisj : ∀ t ∈ Finset.Icc 1 s, ∀ B₁ ∈ ℬ t, ∀ B₂ ∈ ℬ t, B₁ ≠ B₂ → Disjoint B₁ B₂)
    (hNest : ∀ t' t, 1 ≤ t' → t' < t → t ≤ s →
      ∀ B' ∈ ℬ t', ∀ B ∈ ℬ t, (B' ∩ B).Nonempty → B' ⊆ B) :
    ∃ Λtilde : Finset (Fin d → ℤ),
      Λ ⊆ Λtilde ∧
      (∀ x ∈ Λtilde, ∃ y ∈ Λ, ‖x - y‖ ≤ ∑ t ∈ Finset.Icc 1 s, D t) ∧
      (∀ t ∈ Finset.Icc 1 s, ∀ B ∈ ℬ t, (Λtilde ∩ B).Nonempty → B ⊆ Λtilde) := by
  classical
  have hStrong : ∀ (n : ℕ) (Λ₀ : Finset (Fin d → ℤ)),
      (∀ t ∈ Finset.Icc 1 n, 0 ≤ D t) →
      (∀ t ∈ Finset.Icc 1 n, ∀ B ∈ ℬ t, ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≤ D t) →
      (∀ t ∈ Finset.Icc 1 n, ∀ B₁ ∈ ℬ t, ∀ B₂ ∈ ℬ t, B₁ ≠ B₂ → Disjoint B₁ B₂) →
      (∀ t' t, 1 ≤ t' → t' < t → t ≤ n →
        ∀ B' ∈ ℬ t', ∀ B ∈ ℬ t, (B' ∩ B).Nonempty → B' ⊆ B) →
      ∃ Λtilde : Finset (Fin d → ℤ),
        Λ₀ ⊆ Λtilde ∧
        (∀ x ∈ Λtilde, ∃ y ∈ Λ₀, ‖x - y‖ ≤ ∑ t ∈ Finset.Icc 1 n, D t) ∧
        (∀ t ∈ Finset.Icc 1 n, ∀ B ∈ ℬ t, (Λtilde ∩ B).Nonempty → B ⊆ Λtilde) ∧
        (∀ x ∈ Λtilde, x ∈ Λ₀ ∨ ∃ t ∈ Finset.Icc 1 n, ∃ B ∈ ℬ t, (Λ₀ ∩ B).Nonempty ∧ x ∈ B) := by
    intro n
    induction n with
    | zero =>
        intro Λ₀ _ _ _ _
        refine ⟨Λ₀, Finset.Subset.rfl, fun x hx ↦ ⟨x, hx, by simp⟩, fun t ht ↦ ?_,
          fun _ hx ↦ Or.inl hx⟩
        simp only [Finset.mem_Icc] at ht; omega
    | succ n ih =>
        intro Λ₀ hDn hDiamn hDisjn hNestn
        have hn_mem : n + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        obtain ⟨Λ', hΛ₀Λ', hdist', hclosed', hmem'⟩ := enlargeOneScale Λ₀ (ℬ (n + 1)) (D (n + 1))
          (hDn _ hn_mem) (hDiamn _ hn_mem) (hDisjn _ hn_mem)
        have hIcc_le : ∀ {t}, t ∈ Finset.Icc 1 n → t ∈ Finset.Icc 1 (n + 1) := fun ht ↦
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩
        obtain ⟨Λtilde, hΛ'tilde, hdist_low, hclosed_low, hmem_low⟩ := ih Λ'
          (fun t ht ↦ hDn t (hIcc_le ht)) (fun t ht ↦ hDiamn t (hIcc_le ht))
          (fun t ht ↦ hDisjn t (hIcc_le ht)) (fun t' t ht' hlt htn ↦ hNestn t' t ht' hlt (by omega))
        refine ⟨Λtilde, hΛ₀Λ'.trans hΛ'tilde, fun x hx ↦ ?_, fun t ht B hB hne ↦ ?_, fun x hx ↦ ?_⟩
        · obtain ⟨z, hzΛ', hxz⟩ := hdist_low x hx
          obtain ⟨y, hyΛ₀, hzy⟩ := hdist' z hzΛ'
          refine ⟨y, hyΛ₀, ?_⟩
          rw [Finset.sum_Icc_succ_top (by omega)]
          calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := by abel_nf
            _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
            _ ≤ (∑ t ∈ Finset.Icc 1 n, D t) + D (n + 1) := add_le_add hxz hzy
        · rw [Finset.mem_Icc] at ht
          rcases Nat.lt_or_eq_of_le ht.2 with hlt | rfl
          · exact hclosed_low t (Finset.mem_Icc.mpr ⟨ht.1, by omega⟩) B hB hne
          · obtain ⟨z, hz⟩ := hne; rw [Finset.mem_inter] at hz
            rcases hmem_low z hz.1 with hzΛ' | ⟨t', ht', B', hB', hΛ'B', hzB'⟩
            · exact (hclosed' B hB ⟨z, Finset.mem_inter.mpr ⟨hzΛ', hz.2⟩⟩).trans hΛ'tilde
            · have ht'_mem := Finset.mem_Icc.mp ht'
              have hB'B := hNestn t' (n + 1) ht'_mem.1 (by have := ht'_mem.2; omega) le_rfl
                B' hB' B hB ⟨z, Finset.mem_inter.mpr ⟨hzB', hz.2⟩⟩
              obtain ⟨w, hw⟩ := hΛ'B'; rw [Finset.mem_inter] at hw
              exact (hclosed' B hB ⟨w, Finset.mem_inter.mpr ⟨hw.1, hB'B hw.2⟩⟩).trans hΛ'tilde
        · rcases hmem_low x hx with hxΛ' | ⟨t', ht', B', hB', hΛ'B', hxB'⟩
          · rcases hmem' x hxΛ' with hxΛ₀ | ⟨B, hB, hΛ₀B, hxB⟩
            · exact Or.inl hxΛ₀
            · exact Or.inr ⟨n + 1, hn_mem, B, hB, hΛ₀B, hxB⟩
          · obtain ⟨w, hw⟩ := hΛ'B'; rw [Finset.mem_inter] at hw
            rcases hmem' w hw.1 with hwΛ₀ | ⟨B, hB, hΛ₀B, hwB⟩
            · exact Or.inr ⟨t', hIcc_le ht', B', hB', ⟨w, Finset.mem_inter.mpr ⟨hwΛ₀, hw.2⟩⟩, hxB'⟩
            · have ht'_mem := Finset.mem_Icc.mp ht'
              have hB'B := hNestn t' (n + 1) ht'_mem.1 (by have := ht'_mem.2; omega) le_rfl
                B' hB' B hB ⟨w, Finset.mem_inter.mpr ⟨hw.2, hwB⟩⟩
              exact Or.inr ⟨n + 1, hn_mem, B, hB, hΛ₀B, hB'B hxB'⟩
  obtain ⟨Λtilde, h1, h2, h3, _⟩ := hStrong s Λ hD hDiam hDisj hNest
  exact ⟨Λtilde, h1, h2, h3⟩

end NestedEnlargement

end Papers.arxiv_2408_01913

