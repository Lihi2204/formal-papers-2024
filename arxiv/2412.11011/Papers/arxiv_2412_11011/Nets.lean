module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Santos Monteiro, "Algebraic
   Topology Without Open Sets: A Net Approach to Homotopy Theory in Limit Spaces",
   arXiv:2412.11011 (v1), https://arxiv.org/abs/2412.11011v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_11011.Filters

/-!
# Directed Nets, Tagged Partitions, Net-Filter Equivalence, Subnets, and Mixings

Directed preorder nets, tagged interval partitions and Riemann--Stieltjes sum nets, divisibility
net convergence, surjectivity of the induced-filter map from bundled nets to proper filters, net
characterizations of closure, open sets, and continuity, Aarnes--Andenaes subnets, and universal
net mixings for Section 1.2 of `arXiv:2412.11011v1` (Rodrigo Santos Monteiro).

## Main declarations

- `Papers.arxiv_2412_11011.Topology.UntaggedPartition`, `TaggedPartition`, `riemannStieltjesNet`,
  `DivPNat`, `not_exists_tendsto_neg_one_pow_pnat`, `tendsto_neg_one_pow_divPNat`: partition nets,
  Riemann--Stieltjes sums, and divisibility order sensitivity.
- `Papers.arxiv_2412_11011.Topology.Net.ofFilter`, `Net.inducedFilter_ofFilter`,
  `Net.inducedFilter_surjective`, `mem_closure_iff_exists_net_tendsto`,
  `isOpen_iff_forall_net_tendsto`, `continuous_iff_forall_net_tendsto`: filter-to-net surjectivity
  and net characterizations of topology.
- `Papers.arxiv_2412_11011.Topology.isAASubnet_iff_forall_exists_tail`, `IsAASubnet.tendsto`,
  `MixingDom`, `exists_isNetMixing_inducedNetFilter_eq_sup`, `IsNetMixing.tendsto`: subnets and
  net mixings.

## Source correspondence

- Preprint: Rodrigo Santos Monteiro, `arXiv:2412.11011v1` (`TCC-Arxiv.tex`):
  `\label{prop1.2.1}`, `\label{mixing}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11011

open _root_.Filter _root_.Set _root_.Topology Topology
open scoped Filter

namespace Topology

/-! ### Section 1.2: Directed Nets, Partitions, Topological Characterizations, and Mixings -/

section LinearOrderAndSequenceNets

/-- Every linear order `T` is upward directed under `(· ≤ ·)`. -/
theorem isDirected_le_of_linearOrder (T : Type*) [LinearOrder T] : IsDirected T (· ≤ ·) :=
  inferInstance
/-- For any sequence `s : ℕ → X`, `inducedNetFilter s = Filter.seqTailFilter s`. -/
@[simp, grind =] theorem inducedNetFilter_eq_seqTailFilter {X : Type*} (s : ℕ → X) :
    inducedNetFilter s = Filter.seqTailFilter s := by
  rw [inducedNetFilter_def, Filter.seqTailFilter_def]

end LinearOrderAndSequenceNets

section PartitionsAndRiemannStieltjes

universe u

/-- An untagged partition `P = ⟨p₀, p₁, …, pₙ⟩` of `[a, b]` in `ℝ` with `0 < n`, `p₀ = a`,
`pₙ = b`, and `Monotone pts`. -/
structure UntaggedPartition (a b : ℝ) where
  /-- Number of subintervals `n ∈ ℕ \ {0}`. -/
  n : ℕ
  /-- Positivity `0 < n` of the subinterval count. -/
  hn : 0 < n
  /-- Monotone tuple `p₀, p₁, …, pₙ` of partition endpoints. -/
  pts : Fin (n + 1) → ℝ
  /-- Left endpoint condition `p₀ = a`. -/
  pts_zero : pts 0 = a
  /-- Right endpoint condition `pₙ = b`. -/
  pts_last : pts (Fin.last n) = b
  /-- Monotonicity `pᵢ ≤ pⱼ` whenever `i ≤ j`. -/
  monotone : Monotone pts

namespace UntaggedPartition

variable {a b : ℝ}

/-- Every untagged partition of `[a, b]` witnesses `a ≤ b`. -/
theorem le_endpoints (P : UntaggedPartition a b) : a ≤ b :=
  calc a = P.pts 0 := P.pts_zero.symm
    _ ≤ P.pts (Fin.last P.n) := P.monotone (Fin.zero_le (Fin.last P.n))
    _ = b := P.pts_last
/-- Every partition point `P.pts i` lies in `Set.Icc a b`. -/
theorem pts_mem_Icc (P : UntaggedPartition a b) (i : Fin (P.n + 1)) : P.pts i ∈ Set.Icc a b :=
  ⟨P.pts_zero.symm.trans_le (P.monotone (Fin.zero_le i)),
    (P.monotone (Fin.le_last i)).trans P.pts_last.le⟩
/-- Partition endpoint `P.pts i` bundled as an element of `Set.Icc a b`. -/
def ptsPt (P : UntaggedPartition a b) (i : Fin (P.n + 1)) : Set.Icc a b :=
  ⟨P.pts i, P.pts_mem_Icc i⟩
theorem ptsPt_def (P : UntaggedPartition a b) (i : Fin (P.n + 1)) :
    P.ptsPt i = ⟨P.pts i, P.pts_mem_Icc i⟩ := rfl
@[simp, grind =] theorem coe_ptsPt (P : UntaggedPartition a b) (i : Fin (P.n + 1)) :
    (P.ptsPt i : ℝ) = P.pts i := rfl

/-- The norm (mesh) `‖P‖ = max {pᵢ - pᵢ₋₁ : 1 ≤ i ≤ n}` of an untagged partition `P`. -/
def mesh (P : UntaggedPartition a b) : ℝ :=
  let _ : Nonempty (Fin P.n) := Fin.pos_iff_nonempty.mp P.hn
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc)
theorem mesh_def (P : UntaggedPartition a b) :
    P.mesh = let _ : Nonempty (Fin P.n) := Fin.pos_iff_nonempty.mp P.hn
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc) :=
  rfl
/-- Each subinterval length `P.pts i.succ - P.pts i.castSucc` is bounded above by `P.mesh`. -/
theorem sub_le_mesh (P : UntaggedPartition a b) (i : Fin P.n) :
    P.pts i.succ - P.pts i.castSucc ≤ P.mesh := by
  let _ : Nonempty (Fin P.n) := Fin.pos_iff_nonempty.mp P.hn
  exact Finset.le_sup' (f := fun j : Fin P.n ↦ P.pts j.succ - P.pts j.castSucc) (Finset.mem_univ i)
/-- `P.mesh ≤ c` holds iff every subinterval length is at most `c`. -/
theorem mesh_le_iff {P : UntaggedPartition a b} {c : ℝ} :
    P.mesh ≤ c ↔ ∀ i : Fin P.n, P.pts i.succ - P.pts i.castSucc ≤ c := by
  let _ : Nonempty (Fin P.n) := Fin.pos_iff_nonempty.mp P.hn
  simpa only [mesh_def, Finset.mem_univ, forall_true_left] using
    (Finset.sup'_le_iff Finset.univ_nonempty (fun j : Fin P.n ↦ P.pts j.succ - P.pts j.castSucc))
/-- The mesh of any untagged partition is nonnegative. -/
theorem mesh_nonneg (P : UntaggedPartition a b) : 0 ≤ P.mesh :=
  (sub_nonneg.mpr (P.monotone (Fin.castSucc_le_succ ⟨0, P.hn⟩))).trans (P.sub_le_mesh ⟨0, P.hn⟩)

private lemma pts_le_add_mul (P : UntaggedPartition a b) :
    ∀ (k : ℕ) (hk : k ≤ P.n), P.pts ⟨k, Nat.lt_succ_of_le hk⟩ ≤ a + (k : ℝ) * P.mesh
  | 0, _ => by simp [P.pts_zero]
  | k + 1, hk => by
    have ih := pts_le_add_mul P k (Nat.le_of_succ_le hk)
    have hstep := P.sub_le_mesh ⟨k, hk⟩
    change P.pts ⟨k + 1, _⟩ - P.pts ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ ≤ P.mesh at hstep
    push_cast; linarith
/-- On a non-degenerate interval `a < b`, every untagged partition has strictly positive mesh. -/
theorem mesh_pos (hab : a < b) (P : UntaggedPartition a b) : 0 < P.mesh := by
  have hlast : b ≤ a + (P.n : ℝ) * P.mesh := by
    have h := pts_le_add_mul P P.n le_rfl
    have heq : (⟨P.n, Nat.lt_succ_of_le le_rfl⟩ : Fin (P.n + 1)) = Fin.last P.n := rfl
    rw [heq, P.pts_last] at h; exact h
  exact pos_of_mul_pos_right (by linarith) (Nat.cast_pos.mpr P.hn).le

/-- Refinement preorder on `UntaggedPartition a b`: `Q ≤ P` iff `P.mesh ≤ Q.mesh`. -/
instance instPreorder : Preorder (UntaggedPartition a b) where
  le Q P := P.mesh ≤ Q.mesh; le_refl _ := le_rfl; le_trans _ _ _ h₁ h₂ := h₂.trans h₁
@[simp, grind =] theorem le_iff {Q P : UntaggedPartition a b} : Q ≤ P ↔ P.mesh ≤ Q.mesh := Iff.rfl

/-- The uniform `N`-subdivision of `[a, b]` for `a ≤ b` and `0 < N`. -/
noncomputable def uniform (hab : a ≤ b) (N : ℕ) (hN : 0 < N) : UntaggedPartition a b where
  n := N; hn := hN; pts k := a + (k : ℝ) * ((b - a) / N); pts_zero := by simp
  pts_last := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; simp [Fin.last, mul_div_cancel₀ _ hN0]
  monotone i j hij := by
    have hstep : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
    dsimp only; linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hstep]
theorem uniform_def (hab : a ≤ b) (N : ℕ) (hN : 0 < N) :
    uniform hab N hN =
      { n := N, hn := hN, pts := fun k ↦ a + (k : ℝ) * ((b - a) / N),
        pts_zero := (uniform hab N hN).pts_zero, pts_last := (uniform hab N hN).pts_last,
        monotone := (uniform hab N hN).monotone } := rfl
/-- The mesh of the uniform `N`-subdivision of `[a, b]` equals `(b - a) / N`. -/
@[simp] theorem mesh_uniform (hab : a ≤ b) (N : ℕ) (hN : 0 < N) :
    (uniform hab N hN).mesh = (b - a) / N := by
  have hsub : ∀ i : Fin (uniform hab N hN).n,
      (uniform hab N hN).pts i.succ - (uniform hab N hN).pts i.castSucc = (b - a) / N := fun i ↦ by
    change a + ((i : ℕ) + 1 : ℕ) * ((b - a) / N) - (a + (i : ℕ) * ((b - a) / N)) = (b - a) / N
    push_cast; ring
  refine le_antisymm (mesh_le_iff.mpr fun i ↦ (hsub i).le) ?_
  let i₀ : Fin (uniform hab N hN).n := ⟨0, hN⟩
  rw [← hsub i₀]; exact (uniform hab N hN).sub_le_mesh i₀

end UntaggedPartition

/-- A tagged partition `⟨P, T⟩` of `[a, b]` consisting of an untagged partition `P` together with
tags `tᵢ ∈ [pᵢ, pᵢ₊₁]` on each subinterval. -/
structure TaggedPartition (a b : ℝ) where
  /-- Underlying untagged partition of `[a, b]`. -/
  partition : UntaggedPartition a b
  /-- Tag point `tᵢ` chosen in each subinterval. -/
  tags : Fin partition.n → ℝ
  /-- Membership `pᵢ ≤ tᵢ ≤ pᵢ₊₁` of each tag in its subinterval. -/
  mem_interval :
    ∀ i : Fin partition.n, partition.pts i.castSucc ≤ tags i ∧ tags i ≤ partition.pts i.succ

namespace TaggedPartition

variable {a b : ℝ}

/-- Preorder on `TaggedPartition a b` ordered by decreasing mesh. -/
instance instPreorder : Preorder (TaggedPartition a b) where
  le P Q := Q.partition.mesh ≤ P.partition.mesh; le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
@[simp, grind =] theorem le_iff {P Q : TaggedPartition a b} :
    P ≤ Q ↔ Q.partition.mesh ≤ P.partition.mesh := Iff.rfl

/-- Every tag point `P.tags i` lies in `Set.Icc a b`. -/
theorem tags_mem_Icc (P : TaggedPartition a b) (i : Fin P.partition.n) : P.tags i ∈ Set.Icc a b :=
  ⟨(P.partition.pts_mem_Icc i.castSucc).1.trans (P.mem_interval i).1,
    (P.mem_interval i).2.trans (P.partition.pts_mem_Icc i.succ).2⟩
/-- Tag point `P.tags i` bundled as an element of `Set.Icc a b`. -/
def tagPt (P : TaggedPartition a b) (i : Fin P.partition.n) : Set.Icc a b :=
  ⟨P.tags i, P.tags_mem_Icc i⟩
theorem tagPt_def (P : TaggedPartition a b) (i : Fin P.partition.n) :
    P.tagPt i = ⟨P.tags i, P.tags_mem_Icc i⟩ := rfl
@[simp, grind =] theorem coe_tagPt (P : TaggedPartition a b) (i : Fin P.partition.n) :
    (P.tagPt i : ℝ) = P.tags i := rfl

/-- Canonical left-endpoint tagging associated to any `P : UntaggedPartition a b`. -/
def ofUntagged (P : UntaggedPartition a b) : TaggedPartition a b where
  partition := P; tags i := P.pts i.castSucc
  mem_interval i := ⟨le_rfl, P.monotone (Fin.castSucc_le_succ i)⟩
theorem ofUntagged_def (P : UntaggedPartition a b) :
    ofUntagged P =
      { partition := P, tags := fun i ↦ P.pts i.castSucc,
        mem_interval := fun i ↦ ⟨le_rfl, P.monotone (Fin.castSucc_le_succ i)⟩ } := rfl
@[simp, grind =] theorem ofUntagged_partition (P : UntaggedPartition a b) :
    (ofUntagged P).partition = P := rfl

/-- For `a < b`, the type `TaggedPartition a b` of tagged partitions of `[a, b]` is nonempty. -/
theorem nonempty_of_lt (hab : a < b) : Nonempty (TaggedPartition a b) :=
  ⟨ofUntagged (UntaggedPartition.uniform hab.le 1 Nat.one_pos)⟩
/-- For `a < b`, `TaggedPartition a b` is upward directed under reverse mesh comparison. -/
theorem isDirected_of_lt (hab : a < b) : IsDirected (TaggedPartition a b) (· ≤ ·) := by
  refine ⟨fun P₁ P₂ ↦ ?_⟩
  let ε : ℝ := min P₁.partition.mesh P₂.partition.mesh
  have hε : 0 < ε := lt_min (P₁.partition.mesh_pos hab) (P₂.partition.mesh_pos hab)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / ε)
  have hN_pos : 0 < N := Nat.cast_pos.mp ((div_pos (sub_pos.mpr hab) hε).trans hN)
  let Q := ofUntagged (UntaggedPartition.uniform hab.le N hN_pos)
  have hmesh : Q.partition.mesh ≤ ε := by
    rw [ofUntagged_partition, UntaggedPartition.mesh_uniform,
      div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
    linarith [(div_lt_iff₀ hε).mp hN]
  exact ⟨Q, hmesh.trans (min_le_left _ _), hmesh.trans (min_le_right _ _)⟩

/-- The Riemann--Stieltjes sum `∑ᵢ (α(pᵢ₊₁) - α(pᵢ)) • f(tᵢ)` over `P : TaggedPartition a b`. -/
def riemannStieltjesSum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Set.Icc a b → E) (α : Set.Icc a b → ℝ) (P : TaggedPartition a b) : E :=
  ∑ i : Fin P.partition.n,
    (α (P.partition.ptsPt i.succ) - α (P.partition.ptsPt i.castSucc)) • f (P.tagPt i)
theorem riemannStieltjesSum_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Set.Icc a b → E) (α : Set.Icc a b → ℝ) (P : TaggedPartition a b) :
    P.riemannStieltjesSum f α =
      ∑ i : Fin P.partition.n,
        (α (P.partition.ptsPt i.succ) - α (P.partition.ptsPt i.castSucc)) • f (P.tagPt i) := rfl

end TaggedPartition

/-- Universe-lifted `ULift` preserves upward directedness of `(· ≤ ·)`. -/
scoped instance instIsDirectedULift {D : Type*} [Preorder D] [IsDirected D (· ≤ ·)] :
    IsDirected (ULift.{u} D) (· ≤ ·) where
  directed a b := let ⟨c, hac, hbc⟩ := exists_ge_ge a.down b.down; ⟨ULift.up c, hac, hbc⟩

section RiemannStieltjesNet
variable {a b : ℝ} {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Bundled Riemann--Stieltjes sum net on `[a, b]` (`a < b`) in a real vector space `E : Type u`,
indexed by `ULift.{u} (TaggedPartition a b)` ordered by decreasing partition mesh. -/
def riemannStieltjesNet (hab : a < b) (f : Set.Icc a b → E) (α : Set.Icc a b → ℝ) : Net E :=
  let _ : Nonempty (TaggedPartition a b) := TaggedPartition.nonempty_of_lt hab
  let _ : IsDirected (TaggedPartition a b) (· ≤ ·) := TaggedPartition.isDirected_of_lt hab
  { Dom := ULift.{u} (TaggedPartition a b), toFun := fun P ↦ P.down.riemannStieltjesSum f α }
theorem riemannStieltjesNet_def (hab : a < b) (f : Set.Icc a b → E) (α : Set.Icc a b → ℝ) :
    riemannStieltjesNet hab f α =
      let _ : Nonempty (TaggedPartition a b) := TaggedPartition.nonempty_of_lt hab
      let _ : IsDirected (TaggedPartition a b) (· ≤ ·) := TaggedPartition.isDirected_of_lt hab
      { Dom := ULift.{u} (TaggedPartition a b)
        toFun := fun P ↦ P.down.riemannStieltjesSum f α } := rfl
@[simp, grind =] theorem riemannStieltjesNet_dom (hab : a < b)
    (f : Set.Icc a b → E) (α : Set.Icc a b → ℝ) :
    (riemannStieltjesNet hab f α).Dom = ULift.{u} (TaggedPartition a b) := rfl
@[simp, grind =] theorem riemannStieltjesNet_toFun_apply (hab : a < b)
    (f : Set.Icc a b → E) (α : Set.Icc a b → ℝ) (P : ULift.{u} (TaggedPartition a b)) :
    (riemannStieltjesNet hab f α).toFun P = P.down.riemannStieltjesSum f α := rfl
/-- The filter induced by `riemannStieltjesNet hab f α` coincides with `inducedNetFilter` on
`TaggedPartition a b`. -/
@[simp, grind =] theorem inducedFilter_riemannStieltjesNet (hab : a < b)
    (f : Set.Icc a b → E) (α : Set.Icc a b → ℝ) :
    (riemannStieltjesNet hab f α).inducedFilter =
      inducedNetFilter (fun P : TaggedPartition a b ↦ P.riemannStieltjesSum f α) := by
  let _ : Nonempty (TaggedPartition a b) := TaggedPartition.nonempty_of_lt hab
  let _ : IsDirected (TaggedPartition a b) (· ≤ ·) := TaggedPartition.isDirected_of_lt hab
  ext A; rw [Net.mem_inducedFilter_iff, mem_inducedNetFilter_iff]
  exact ⟨fun ⟨P', hP'⟩ ↦ ⟨P'.down, fun P hP ↦ hP' (ULift.up P) hP⟩,
    fun ⟨P', hP'⟩ ↦ ⟨ULift.up P', fun P hP ↦ hP' P.down hP⟩⟩
end RiemannStieltjesNet
end PartitionsAndRiemannStieltjes

section DivPNatRemark
/-- Under the standard linear order on `ℕ+` (`PNat`), the alternating net `n ↦ (-1 : ℝ) ^ (n : ℕ)`
does not converge to any real number. -/
theorem not_exists_tendsto_neg_one_pow_pnat :
    ¬ ∃ x : ℝ, Filter.Tendsto (fun n : ℕ+ ↦ (-1 : ℝ) ^ (n : ℕ)) Filter.atTop (𝓝 x) := by
  rintro ⟨x, hx⟩
  obtain ⟨n₀, hn₀⟩ := Filter.mem_atTop_sets.mp
    (hx (Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)))
  let m₀ : ℕ+ := ⟨2 * (n₀ : ℕ), by positivity⟩; let m₁ : ℕ+ := ⟨2 * (n₀ : ℕ) + 1, by positivity⟩
  have h₀ : (-1 : ℝ) ^ (m₀ : ℕ) ∈ Set.Ioo (x - 1) (x + 1) :=
    hn₀ m₀ (show (n₀ : ℕ) ≤ 2 * (n₀ : ℕ) by omega)
  have h₁ : (-1 : ℝ) ^ (m₁ : ℕ) ∈ Set.Ioo (x - 1) (x + 1) :=
    hn₀ m₁ (show (n₀ : ℕ) ≤ 2 * (n₀ : ℕ) + 1 by omega)
  have heven : (-1 : ℝ) ^ (m₀ : ℕ) = 1 := by
    change (-1 : ℝ) ^ (2 * (n₀ : ℕ)) = 1; rw [pow_mul]; norm_num
  have hodd : (-1 : ℝ) ^ (m₁ : ℕ) = -1 := by
    change (-1 : ℝ) ^ (2 * (n₀ : ℕ) + 1) = -1; rw [pow_succ, pow_mul]; norm_num
  rw [heven, Set.mem_Ioo] at h₀; rw [hodd, Set.mem_Ioo] at h₁; linarith
/-- Wrapper around `ℕ+` equipped with the divisibility preorder `n ≤ m ↔ (n : ℕ) ∣ (m : ℕ)`. -/
@[ext]
structure DivPNat where
  /-- Underlying positive natural number. -/
  val : ℕ+

namespace DivPNat
/-- `DivPNat` is nonempty (`1 ∈ ℕ+`). -/
instance instNonempty : Nonempty DivPNat := ⟨⟨1⟩⟩
/-- Divisibility preorder on `DivPNat`: `n ≤ m` iff `(n.val : ℕ) ∣ (m.val : ℕ)`. -/
instance instPreorder : Preorder DivPNat where
  le n m := (n.val : ℕ) ∣ (m.val : ℕ); le_refl n := dvd_refl (n.val : ℕ)
  le_trans _ _ _ h₁ h₂ := dvd_trans h₁ h₂
@[simp, grind =] theorem le_iff {n m : DivPNat} : n ≤ m ↔ (n.val : ℕ) ∣ (m.val : ℕ) := Iff.rfl
/-- `DivPNat` is upward directed under divisibility (`a, b ≤ a * b`). -/
instance instIsDirected : IsDirected DivPNat (· ≤ ·) where
  directed a b := ⟨⟨a.val * b.val⟩,
    by rw [le_iff, PNat.mul_coe]; exact dvd_mul_right (a.val : ℕ) (b.val : ℕ),
    by rw [le_iff, PNat.mul_coe]; exact dvd_mul_left (b.val : ℕ) (a.val : ℕ)⟩
end DivPNat

/-- Equipped with the divisibility preorder on `DivPNat`, `n ↦ (-1 : ℝ) ^ (n.val : ℕ)` converges
to `(1 : ℝ)` because every multiple of `2` is even. -/
theorem tendsto_neg_one_pow_divPNat :
    Filter.Tendsto (fun n : DivPNat ↦ (-1 : ℝ) ^ (n.val : ℕ)) Filter.atTop (𝓝 (1 : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨⟨⟨2, by decide⟩⟩, fun n hn ↦ ?_⟩
  obtain ⟨k, hk⟩ := DivPNat.le_iff.mp hn; dsimp only at hk ⊢; rw [hk, pow_mul]; norm_num
end DivPNatRemark

section FilterToNetSurjectivity
universe u
namespace Net

/-- Canonical index domain `D_F = {⟨x, A⟩ ∈ X × F | x ∈ A}` in `Type u` associated to `F : Filter X`
on `X : Type u`, ordered by reverse inclusion `p ≤ q ↔ q.val.1.2 ⊆ p.val.1.2`. -/
@[ext]
structure OfFilterDom {X : Type u} (F : Filter X) : Type u where
  /-- Underlying element `⟨(x, A), h⟩` with `A ∈ F` and `x ∈ A`. -/
  val : {p : X × Set X // p.2 ∈ F ∧ p.1 ∈ p.2}

namespace OfFilterDom
variable {X : Type u} {F : Filter X}
/-- Reverse-inclusion preorder on `OfFilterDom F`: `p ≤ q` iff `q.val.1.2 ⊆ p.val.1.2`. -/
instance instPreorder : Preorder (OfFilterDom F) where
  le p q := q.val.1.2 ⊆ p.val.1.2; le_refl _ := Subset.rfl; le_trans _ _ _ h₁ h₂ := h₂.trans h₁
@[simp, grind =] theorem le_iff {p q : OfFilterDom F} : p ≤ q ↔ q.val.1.2 ⊆ p.val.1.2 := Iff.rfl
/-- For a proper filter `F`, `OfFilterDom F` is nonempty. -/
instance instNonempty [F.NeBot] : Nonempty (OfFilterDom F) :=
  let ⟨x, hx⟩ := Filter.nonempty_of_mem (f := F) Filter.univ_mem
  ⟨⟨⟨(x, univ), Filter.univ_mem, hx⟩⟩⟩
/-- For a proper filter `F`, `OfFilterDom F` is upward directed under reverse set inclusion. -/
instance instIsDirected [F.NeBot] : IsDirected (OfFilterDom F) (· ≤ ·) where
  directed p q :=
    have hFG : p.val.1.2 ∩ q.val.1.2 ∈ F := Filter.inter_mem p.val.2.1 q.val.2.1
    let ⟨x, hx⟩ := Filter.nonempty_of_mem hFG
    ⟨⟨⟨(x, p.val.1.2 ∩ q.val.1.2), hFG, hx⟩⟩, inter_subset_left, inter_subset_right⟩
end OfFilterDom

/-- Canonical bundled net `Γ : D_F → X` in the same universe `u` associated to a proper filter
`F : Filter X`, projecting `⟨x, A⟩` to `x`. -/
def ofFilter {X : Type u} (F : Filter X) [F.NeBot] : Net X where
  Dom := OfFilterDom F; toFun p := p.val.1.1
theorem ofFilter_def {X : Type u} (F : Filter X) [F.NeBot] :
    Net.ofFilter F = { Dom := OfFilterDom F, toFun := fun p ↦ p.val.1.1 } := rfl
@[simp, grind =] theorem ofFilter_dom {X : Type u} (F : Filter X) [F.NeBot] :
    (Net.ofFilter F).Dom = OfFilterDom F := rfl
@[simp, grind =] theorem ofFilter_toFun_apply {X : Type u} (F : Filter X) [F.NeBot]
    (p : OfFilterDom F) : (Net.ofFilter F).toFun p = p.val.1.1 := rfl
/-- The filter induced by `Net.ofFilter F` equals the proper filter `F`. -/
@[simp, grind =] theorem inducedFilter_ofFilter {X : Type u} (F : Filter X) [F.NeBot] :
    (Net.ofFilter F).inducedFilter = F := by
  ext A; rw [mem_inducedFilter_iff]
  refine ⟨fun ⟨p', hp'⟩ ↦ Filter.mem_of_superset p'.val.2.1 fun x hx ↦
    hp' ⟨⟨(x, p'.val.1.2), p'.val.2.1, hx⟩⟩ Subset.rfl, fun hA ↦ ?_⟩
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hA
  exact ⟨⟨⟨(x, A), hA, hx⟩⟩, fun p hp ↦ (OfFilterDom.le_iff.mp hp) p.val.2.2⟩

/-- The induced-filter map from `Net X` to `{F : Filter X // F.NeBot}` is surjective. -/
theorem inducedFilter_surjective (X : Type u) :
    Function.Surjective
      (fun φ : Net X ↦ (⟨φ.inducedFilter, inferInstance⟩ : {F : Filter X // F.NeBot})) :=
  fun ⟨F, hF⟩ ↦ let _ := hF; ⟨Net.ofFilter F, Subtype.ext (inducedFilter_ofFilter F)⟩
/-- Every proper set-theoretic filter on `X` is induced by a bundled net in `Net X`. -/
theorem inducedFilter_sets_surjective (X : Type u) :
    Function.Surjective (fun φ : Net X ↦
      (⟨φ.inducedFilter.sets, isProperFilterSets_sets_of_neBot φ.inducedFilter⟩ :
        {Φ : Set (Set X) // IsProperFilterSets Φ})) := by
  intro Φ; let F := properFilterSetsEquiv X Φ; have _ : F.1.NeBot := F.2
  refine ⟨Net.ofFilter F.1, Subtype.ext ?_⟩
  dsimp only; rw [inducedFilter_ofFilter, properFilterSetsEquiv_apply_sets]

end Net

end FilterToNetSurjectivity

section TopologicalNetCharacterizations

universe u v

/-- `x ∈ closure A` iff some bundled net `η : Net ↥A` in `A` converges to `x` in `X`. -/
theorem mem_closure_iff_exists_net_tendsto {X : Type u} [TopologicalSpace X] {A : Set X} {x : X} :
    x ∈ closure A ↔ ∃ η : Net ↥A, Filter.Tendsto (Subtype.val ∘ η.toFun) Filter.atTop (𝓝 x) := by
  constructor
  · intro hx
    let F : Filter ↥A := Filter.comap Subtype.val (𝓝 x)
    have _ : F.NeBot := Filter.comap_neBot_of_preimage_nonempty fun V hV ↦
      let ⟨y, hyV, hyA⟩ := mem_closure_iff_nhds.mp hx V hV; ⟨⟨y, hyA⟩, hyV⟩
    refine ⟨Net.ofFilter F, ?_⟩
    change inducedNetFilter (Subtype.val ∘ (Net.ofFilter F).toFun) ≤ 𝓝 x
    rw [inducedNetFilter_comp, ← Net.inducedFilter_def, Net.inducedFilter_ofFilter]
    exact Filter.map_comap_le
  · rintro ⟨η, hη⟩
    rw [mem_closure_iff_nhds]; intro U hU
    obtain ⟨d, hd⟩ := (hη.eventually hU).exists; exact ⟨(η.toFun d).1, hd, (η.toFun d).2⟩
/-- Polymorphic directed-preorder variant of `mem_closure_iff_exists_net_tendsto`. -/
theorem mem_closure_iff_exists_directed_tendsto {X : Type u} [TopologicalSpace X]
    {A : Set X} {x : X} :
    x ∈ closure A ↔
      ∃ (D : Type u) (_ : Preorder D) (_ : IsDirected D (· ≤ ·)) (_ : Nonempty D) (η : D → X),
        (∀ d, η d ∈ A) ∧ Filter.Tendsto η Filter.atTop (𝓝 x) := by
  rw [mem_closure_iff_exists_net_tendsto]
  exact ⟨fun ⟨η, hη⟩ ↦ ⟨η.Dom, η.instPreorder, η.instIsDirected, η.instNonempty,
      Subtype.val ∘ η.toFun, fun d ↦ (η.toFun d).2, hη⟩,
    fun ⟨D, hpre, hdir, hne, η, hηA, hη⟩ ↦
      let _ := hpre; let _ := hdir; let _ := hne
      ⟨{ Dom := D, toFun := fun d ↦ ⟨η d, hηA d⟩ }, hη⟩⟩

/-- `A : Set X` is open iff every `φ : Net X` converging to `x ∈ A` is eventually in `A`. -/
theorem isOpen_iff_forall_net_tendsto {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsOpen A ↔ ∀ (φ : Net X), ∀ x ∈ A, Filter.Tendsto φ.toFun Filter.atTop (𝓝 x) →
      ∃ d' : φ.Dom, ∀ d, d' ≤ d → φ.toFun d ∈ A := by
  refine ⟨fun hA φ x hx hφ ↦ Filter.mem_atTop_sets.mp (hφ (hA.mem_nhds hx)), fun h ↦ ?_⟩
  rw [isOpen_iff_mem_nhds]; intro x hx; by_contra hxA
  let F : Filter X := 𝓝 x ⊓ 𝓟 Aᶜ
  have _ : F.NeBot := Filter.inf_principal_neBot_iff.mpr fun V hV ↦ by
    by_contra hemp; refine hxA (Filter.mem_of_superset hV fun y hyV ↦ ?_)
    by_contra hyA; exact hemp ⟨y, hyV, hyA⟩
  have hconv : Filter.Tendsto (Net.ofFilter F).toFun Filter.atTop (𝓝 x) := by
    change (Net.ofFilter F).inducedFilter ≤ 𝓝 x; rw [Net.inducedFilter_ofFilter]; exact inf_le_left
  have hmemA : A ∈ (Net.ofFilter F).inducedFilter :=
    (Net.mem_inducedFilter_iff (Net.ofFilter F)).mpr (h (Net.ofFilter F) x hx hconv)
  rw [Net.inducedFilter_ofFilter] at hmemA
  obtain ⟨y, hyA, hyAc⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem hmemA (Filter.mem_inf_of_right (Filter.mem_principal_self Aᶜ)))
  exact hyAc hyA

/-- `f : X → Y` is continuous iff it preserves convergence of every bundled net `φ : Net X`. -/
theorem continuous_iff_forall_net_tendsto {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} :
    Continuous f ↔ ∀ (φ : Net X) (x : X),
      Filter.Tendsto φ.toFun Filter.atTop (𝓝 x) →
        Filter.Tendsto (f ∘ φ.toFun) Filter.atTop (𝓝 (f x)) := by
  refine ⟨fun hf _ x hφ ↦ (hf.tendsto x).comp hφ, fun h ↦ continuous_def.mpr fun V hV ↦ ?_⟩
  rw [isOpen_iff_forall_net_tendsto]
  exact fun φ x hx hφ ↦ Filter.mem_atTop_sets.mp (h φ x hφ (hV.mem_nhds hx))

end TopologicalNetCharacterizations

section SubnetsAndMixings

universe u u₁ u₂

/-- Tail characterization of Aarnes--Andenaes subnets on nonempty directed preorders: `ψ` is a
subnet of `φ` iff every tail `{φ d | a ≤ d}` of `φ` contains a tail `{ψ b | b' ≤ b}` of `ψ`. -/
theorem isAASubnet_iff_forall_exists_tail {D₁ D₂ X : Type*}
    [Preorder D₁] [IsDirected D₁ (· ≤ ·)] [Nonempty D₁]
    [Preorder D₂] [IsDirected D₂ (· ≤ ·)] [Nonempty D₂] {φ : D₁ → X} {ψ : D₂ → X} :
    IsAASubnet φ ψ ↔ ∀ a : D₁, ∃ b' : D₂, ∀ b, b' ≤ b → ∃ d, a ≤ d ∧ ψ b = φ d := by
  rw [isAASubnet_iff]
  constructor
  · intro h a
    have htail : {y : X | ∃ d : D₁, a ≤ d ∧ y = φ d} ∈ inducedNetFilter φ :=
      mem_inducedNetFilter_iff.mpr ⟨a, fun d hd ↦ ⟨d, hd, rfl⟩⟩
    exact mem_inducedNetFilter_iff.mp (h htail)
  · intro h A hA
    obtain ⟨a, ha⟩ := mem_inducedNetFilter_iff.mp hA; obtain ⟨b', hb'⟩ := h a
    refine mem_inducedNetFilter_iff.mpr ⟨b', fun b hb ↦ ?_⟩
    obtain ⟨d, had, hψb⟩ := hb' b hb; exact hψb ▸ ha d had
/-- Every Aarnes--Andenaes subnet of a convergent net converges to the same point. -/
theorem IsAASubnet.tendsto {D₁ D₂ X : Type*} [Preorder D₁] [Preorder D₂] [TopologicalSpace X]
    {φ : D₁ → X} {ψ : D₂ → X} {x : X}
    (hsub : IsAASubnet φ ψ) (hφ : Filter.Tendsto φ Filter.atTop (𝓝 x)) :
    Filter.Tendsto ψ Filter.atTop (𝓝 x) := (isAASubnet_iff_le.mp hsub).trans hφ
/-- Bundled `Net X` form of `IsAASubnet.tendsto`. -/
theorem Net.tendsto_of_isAASubnet {X : Type u} [TopologicalSpace X] {φ ψ : Net X} {x : X}
    (hsub : IsAASubnet φ.toFun ψ.toFun) (hφ : Filter.Tendsto φ.toFun Filter.atTop (𝓝 x)) :
    Filter.Tendsto ψ.toFun Filter.atTop (𝓝 x) := hsub.tendsto hφ
/-- The Cartesian product of two upward-directed types is upward directed componentwise. -/
scoped instance instIsDirectedProd {D₁ D₂ : Type*} [LE D₁] [IsDirected D₁ (· ≤ ·)]
    [LE D₂] [IsDirected D₂ (· ≤ ·)] : IsDirected (D₁ × D₂) (· ≤ ·) where
  directed p q :=
    let ⟨a, ha₁, ha₂⟩ := exists_ge_ge p.1 q.1; let ⟨b, hb₁, hb₂⟩ := exists_ge_ge p.2 q.2
    ⟨(a, b), ⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩
/-- Extending `φ : D₁ → X` to `D₁ × D₂` via `Prod.fst` preserves `inducedNetFilter`. -/
@[simp] theorem inducedNetFilter_prod_fst {D₁ X : Type*} (D₂ : Type*)
    [Preorder D₁] [Preorder D₂] [IsDirected D₂ (· ≤ ·)] [Nonempty D₂] (φ : D₁ → X) :
    inducedNetFilter (fun p : D₁ × D₂ ↦ φ p.1) = inducedNetFilter φ := by
  rw [inducedNetFilter_def, inducedNetFilter_def, ← Filter.prod_atTop_atTop_eq]
  change Filter.map (φ ∘ Prod.fst) (Filter.atTop ×ˢ Filter.atTop) = Filter.map φ Filter.atTop
  rw [← Filter.map_map, Filter.map_fst_prod]
/-- Extending `ψ : D₂ → X` to `D₁ × D₂` via `Prod.snd` preserves `inducedNetFilter`. -/
@[simp] theorem inducedNetFilter_prod_snd (D₁ : Type*) {D₂ X : Type*}
    [Preorder D₁] [IsDirected D₁ (· ≤ ·)] [Nonempty D₁] [Preorder D₂] (ψ : D₂ → X) :
    inducedNetFilter (fun p : D₁ × D₂ ↦ ψ p.2) = inducedNetFilter ψ := by
  rw [inducedNetFilter_def, inducedNetFilter_def, ← Filter.prod_atTop_atTop_eq]
  change Filter.map (ψ ∘ Prod.snd) (Filter.atTop ×ˢ Filter.atTop) = Filter.map ψ Filter.atTop
  rw [← Filter.map_map, Filter.map_snd_prod]
/-- For any mixing `IsNetMixing φ ψ ρ` on a preordered domain `D`,
`(inducedNetFilter φ).sets ∩ (inducedNetFilter ψ).sets ⊆ (inducedNetFilter ρ).sets`. -/
theorem IsNetMixing.inter_sets_subset {D X : Type*} [Preorder D] {φ ψ ρ : D → X}
    (h : IsNetMixing φ ψ ρ) :
    (inducedNetFilter φ).sets ∩ (inducedNetFilter ψ).sets ⊆ (inducedNetFilter ρ).sets := by
  rintro A ⟨hAφ, hAψ⟩
  rw [Filter.mem_sets, inducedNetFilter_def, Filter.mem_map] at hAφ hAψ ⊢
  refine Filter.mem_of_superset (Filter.inter_mem hAφ hAψ) fun d ⟨hdφ, hdψ⟩ ↦ ?_
  rcases isNetMixing_iff.mp h d with hρ | hρ
  · change ρ d ∈ A; rw [hρ]; exact hdφ
  · change ρ d ∈ A; rw [hρ]; exact hdψ
/-- Filter-lattice form of `IsNetMixing.inter_sets_subset`:
`inducedNetFilter ρ ≤ inducedNetFilter φ ⊔ inducedNetFilter ψ`. -/
theorem IsNetMixing.inducedNetFilter_le_sup {D X : Type*} [Preorder D] {φ ψ ρ : D → X}
    (h : IsNetMixing φ ψ ρ) :
    inducedNetFilter ρ ≤ inducedNetFilter φ ⊔ inducedNetFilter ψ :=
  fun _ hA ↦ h.inter_sets_subset hA
/-- Every mixing `ρ` of `φ` and `ψ` is an Aarnes--Andenaes subnet of any net `ξ` inducing
`inducedNetFilter φ ⊔ inducedNetFilter ψ`. -/
theorem IsNetMixing.isAASubnet_of_inducedNetFilter_eq_sup {D D' X : Type*}
    [Preorder D] [Preorder D'] {φ ψ ρ : D → X} {ξ : D' → X}
    (h : IsNetMixing φ ψ ρ) (hξ : inducedNetFilter ξ = inducedNetFilter φ ⊔ inducedNetFilter ψ) :
    IsAASubnet ξ ρ := by rw [isAASubnet_iff_le, hξ]; exact h.inducedNetFilter_le_sup
/-- Universal mixing index domain `(D₁ × D₂) × Bool` equipped with the indiscrete preorder on the
`Bool` selector coordinate: `p ≤ q ↔ p.fst ≤ q.fst ∧ p.snd ≤ q.snd`. -/
@[ext]
structure MixingDom (D₁ : Type u₁) (D₂ : Type u₂) : Type (max u₁ u₂) where
  /-- First index coordinate in `D₁`. -/
  fst : D₁
  /-- Second index coordinate in `D₂`. -/
  snd : D₂
  /-- Indiscrete selector bit choosing between the two nets. -/
  choice : Bool

namespace MixingDom
variable {D₁ : Type u₁} {D₂ : Type u₂} {X : Type*}

/-- `MixingDom D₁ D₂` is nonempty whenever `D₁` and `D₂` are nonempty. -/
instance instNonempty [Nonempty D₁] [Nonempty D₂] : Nonempty (MixingDom D₁ D₂) :=
  let ⟨a⟩ := ‹Nonempty D₁›; let ⟨b⟩ := ‹Nonempty D₂›; ⟨⟨a, b, false⟩⟩
/-- Preorder on `MixingDom D₁ D₂` ignoring `choice`: `p ≤ q ↔ p.fst ≤ q.fst ∧ p.snd ≤ q.snd`. -/
instance instPreorder [Preorder D₁] [Preorder D₂] : Preorder (MixingDom D₁ D₂) where
  le p q := p.fst ≤ q.fst ∧ p.snd ≤ q.snd; le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
@[simp, grind =] theorem le_iff [Preorder D₁] [Preorder D₂] {p q : MixingDom D₁ D₂} :
    p ≤ q ↔ p.fst ≤ q.fst ∧ p.snd ≤ q.snd := Iff.rfl
/-- `MixingDom D₁ D₂` is upward directed whenever `D₁` and `D₂` are upward directed preorders. -/
instance instIsDirected [Preorder D₁] [IsDirected D₁ (· ≤ ·)]
    [Preorder D₂] [IsDirected D₂ (· ≤ ·)] : IsDirected (MixingDom D₁ D₂) (· ≤ ·) where
  directed p q :=
    let ⟨a, ha₁, ha₂⟩ := exists_ge_ge p.fst q.fst; let ⟨b, hb₁, hb₂⟩ := exists_ge_ge p.snd q.snd
    ⟨⟨a, b, false⟩, ⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩

/-- Extension of `φ : D₁ → X` to `MixingDom D₁ D₂` along `fst`. -/
def leftNet (φ : D₁ → X) (D₂ : Type u₂) (p : MixingDom D₁ D₂) : X := φ p.fst
theorem leftNet_def (φ : D₁ → X) (D₂ : Type u₂) :
    leftNet φ D₂ = fun p : MixingDom D₁ D₂ ↦ φ p.fst := rfl
@[simp, grind =] theorem leftNet_apply (φ : D₁ → X) (D₂ : Type u₂) (p : MixingDom D₁ D₂) :
    leftNet φ D₂ p = φ p.fst := rfl
/-- Extension of `ψ : D₂ → X` to `MixingDom D₁ D₂` along `snd`. -/
def rightNet (D₁ : Type u₁) (ψ : D₂ → X) (p : MixingDom D₁ D₂) : X := ψ p.snd
theorem rightNet_def (D₁ : Type u₁) (ψ : D₂ → X) :
    rightNet D₁ ψ = fun p : MixingDom D₁ D₂ ↦ ψ p.snd := rfl
@[simp, grind =] theorem rightNet_apply (D₁ : Type u₁) (ψ : D₂ → X) (p : MixingDom D₁ D₂) :
    rightNet D₁ ψ p = ψ p.snd := rfl
/-- Canonical universal mixing of `φ : D₁ → X` and `ψ : D₂ → X` on `MixingDom D₁ D₂`. -/
def mixNet (φ : D₁ → X) (ψ : D₂ → X) (p : MixingDom D₁ D₂) : X :=
  cond p.choice (ψ p.snd) (φ p.fst)
theorem mixNet_def (φ : D₁ → X) (ψ : D₂ → X) :
    mixNet φ ψ = fun p : MixingDom D₁ D₂ ↦ cond p.choice (ψ p.snd) (φ p.fst) := rfl
@[simp, grind =] theorem mixNet_apply_false (φ : D₁ → X) (ψ : D₂ → X) (a : D₁) (b : D₂) :
    mixNet φ ψ ⟨a, b, false⟩ = φ a := rfl
@[simp, grind =] theorem mixNet_apply_true (φ : D₁ → X) (ψ : D₂ → X) (a : D₁) (b : D₂) :
    mixNet φ ψ ⟨a, b, true⟩ = ψ b := rfl
/-- `MixingDom.mixNet φ ψ` is a pointwise mixing of `leftNet φ D₂` and `rightNet D₁ ψ`. -/
theorem isNetMixing_mixNet (φ : D₁ → X) (ψ : D₂ → X) :
    IsNetMixing (leftNet φ D₂) (rightNet D₁ ψ) (mixNet φ ψ) := by
  intro p; cases h : p.choice <;> simp [mixNet, h]

end MixingDom

/-- `MixingDom.leftNet φ D₂` induces the same filter as `φ` on nonempty directed preorders. -/
@[simp, grind =] theorem inducedNetFilter_leftNet {D₁ : Type u₁} (D₂ : Type u₂) {X : Type*}
    [Preorder D₁] [IsDirected D₁ (· ≤ ·)] [Nonempty D₁]
    [Preorder D₂] [IsDirected D₂ (· ≤ ·)] [Nonempty D₂] (φ : D₁ → X) :
    inducedNetFilter (MixingDom.leftNet φ D₂) = inducedNetFilter φ := by
  ext A; rw [mem_inducedNetFilter_iff, mem_inducedNetFilter_iff]
  refine ⟨fun ⟨p', hp'⟩ ↦ ⟨p'.fst, fun a ha ↦ hp' ⟨a, p'.snd, false⟩ ⟨ha, le_rfl⟩⟩, ?_⟩
  obtain ⟨b₀⟩ := ‹Nonempty D₂›
  exact fun ⟨a', ha'⟩ ↦ ⟨⟨a', b₀, false⟩, fun p hp ↦ ha' p.fst hp.1⟩
/-- `MixingDom.rightNet D₁ ψ` induces the same filter as `ψ` on nonempty directed preorders. -/
@[simp, grind =] theorem inducedNetFilter_rightNet (D₁ : Type u₁) {D₂ : Type u₂} {X : Type*}
    [Preorder D₁] [IsDirected D₁ (· ≤ ·)] [Nonempty D₁]
    [Preorder D₂] [IsDirected D₂ (· ≤ ·)] [Nonempty D₂] (ψ : D₂ → X) :
    inducedNetFilter (MixingDom.rightNet D₁ ψ) = inducedNetFilter ψ := by
  ext A; rw [mem_inducedNetFilter_iff, mem_inducedNetFilter_iff]
  refine ⟨fun ⟨p', hp'⟩ ↦ ⟨p'.snd, fun b hb ↦ hp' ⟨p'.fst, b, false⟩ ⟨le_rfl, hb⟩⟩, ?_⟩
  obtain ⟨a₀⟩ := ‹Nonempty D₁›
  exact fun ⟨b', hb'⟩ ↦ ⟨⟨a₀, b', false⟩, fun p hp ↦ hb' p.snd hp.2⟩
/-- `MixingDom.mixNet φ ψ` induces the exact join `inducedNetFilter φ ⊔ inducedNetFilter ψ`. -/
@[simp, grind =] theorem inducedNetFilter_mixNet {D₁ : Type u₁} {D₂ : Type u₂} {X : Type*}
    [Preorder D₁] [IsDirected D₁ (· ≤ ·)] [Nonempty D₁]
    [Preorder D₂] [IsDirected D₂ (· ≤ ·)] [Nonempty D₂] (φ : D₁ → X) (ψ : D₂ → X) :
    inducedNetFilter (MixingDom.mixNet φ ψ) = inducedNetFilter φ ⊔ inducedNetFilter ψ := by
  refine le_antisymm ?_ fun A hA ↦ ?_
  · rw [← inducedNetFilter_leftNet D₂ φ, ← inducedNetFilter_rightNet D₁ ψ]
    exact (MixingDom.isNetMixing_mixNet φ ψ).inducedNetFilter_le_sup
  · obtain ⟨p', hp'⟩ := mem_inducedNetFilter_iff.mp hA
    exact ⟨mem_inducedNetFilter_iff.mpr ⟨p'.fst, fun a ha ↦ hp' ⟨a, p'.snd, false⟩ ⟨ha, le_rfl⟩⟩,
      mem_inducedNetFilter_iff.mpr ⟨p'.snd, fun b hb ↦ hp' ⟨p'.fst, b, true⟩ ⟨le_rfl, hb⟩⟩⟩
/-- Any two nets `φ : D₁ → X` and `ψ : D₂ → X` indexed in `Type u` admit a common directed domain
`D : Type u` and `φ' ψ' ρ' : D → X` with `IsNetMixing φ' ψ' ρ'` and `ρ'^↑ = φ^↑ ⊔ ψ^↑`. -/
theorem exists_isNetMixing_inducedNetFilter_eq_sup {D₁ D₂ : Type u} {X : Type*}
    [Preorder D₁] [IsDirected D₁ (· ≤ ·)] [Nonempty D₁]
    [Preorder D₂] [IsDirected D₂ (· ≤ ·)] [Nonempty D₂] (φ : D₁ → X) (ψ : D₂ → X) :
    ∃ (D : Type u) (_ : Preorder D) (_ : IsDirected D (· ≤ ·)) (_ : Nonempty D) (φ' ψ' ρ' : D → X),
      inducedNetFilter φ' = inducedNetFilter φ ∧ inducedNetFilter ψ' = inducedNetFilter ψ ∧
        IsNetMixing φ' ψ' ρ' ∧ inducedNetFilter ρ' = inducedNetFilter φ ⊔ inducedNetFilter ψ :=
  ⟨MixingDom D₁ D₂, inferInstance, inferInstance, inferInstance,
    MixingDom.leftNet φ D₂, MixingDom.rightNet D₁ ψ, MixingDom.mixNet φ ψ,
    inducedNetFilter_leftNet D₂ φ, inducedNetFilter_rightNet D₁ ψ,
    MixingDom.isNetMixing_mixNet φ ψ, inducedNetFilter_mixNet φ ψ⟩
/-- If `φ` and `ψ` converge to `x` and `IsNetMixing φ ψ ρ`, then `ρ` converges to `x`. -/
theorem IsNetMixing.tendsto {D X : Type*} [Preorder D] [TopologicalSpace X]
    {φ ψ ρ : D → X} {x : X} (h : IsNetMixing φ ψ ρ)
    (hφ : Filter.Tendsto φ Filter.atTop (𝓝 x)) (hψ : Filter.Tendsto ψ Filter.atTop (𝓝 x)) :
    Filter.Tendsto ρ Filter.atTop (𝓝 x) := h.inducedNetFilter_le_sup.trans (sup_le hφ hψ)

end SubnetsAndMixings
end Topology

end Papers.arxiv_2412_11011
