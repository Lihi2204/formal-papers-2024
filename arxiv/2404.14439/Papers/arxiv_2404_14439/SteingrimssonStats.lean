module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Acharyya,
   "Type B Set partitions, an analogue of restricted growth functions",
   arXiv:2404.14439 (v1), https://arxiv.org/abs/2404.14439v1.
   Original paper copyright (c) 2024 Amrita Acharyya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2404_14439.RestrictedGrowth

/-!
# Steingrímsson's Ten Statistics and Symmetries on Ordered Set Partitions

This module formalizes Steingrímsson's ten statistics ($ros, rob, rcs, rcb, los, lob, lcs, lcb,
rsb, lsb$), the shifted statistics ($\mathrm{ROS}, \mathrm{RCB}, \mathrm{LOS}, \mathrm{LCB}$),
and the block-reversal and letter-complement symmetries on $O\Pi_{n,k}$ (`arXiv:2404.14439v1`,
lines 158--186, 256--257, 277--290).

## Main declarations

- `Papers.arxiv_2404_14439.OrderedSetPartition.openers`, `closers`, `ros`--`lsb`,
  `capROS`--`capLCB`.
- `OrderedSetPartition.reverseBlocks`, `reverseBlocksEquiv`, `los_reverseBlocks`,
  `lcb_reverseBlocks`.
- `OrderedSetPartition.complement`, `complementEquiv`, `rcb_complement`, `rcs_complement`.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.14439v1`, lines 158--186,
256--257, 277--290):
- Definition 3 (lines 158--184) & benchmarks (lines 256--257, 277--278):
  `OrderedSetPartition.ros`--`OrderedSetPartition.lsb`,
  `OrderedSetPartition.ros_examplePartition`, `OrderedSetPartition.los_examplePartition`.
- Reversal & complement symmetries (lines 279--295): `OrderedSetPartition.rcb_complement`,
  `OrderedSetPartition.rcs_complement`, `OrderedSetPartition.los_reverseBlocks`,
  `OrderedSetPartition.lcb_reverseBlocks`.
-/

@[expose] public section

namespace Papers.arxiv_2404_14439

open scoped Finset

/-! ### 3. Steingrímsson's Ten Statistics on Ordered Set Partitions -/

namespace OrderedSetPartition

section SteingrimssonStats
variable {n k : ℕ}

/-- Set $\mathrm{open}\,\pi$ of block openers of `π`. -/
def openers (π : OrderedSetPartition n k) : Finset ℕ := Finset.univ.image π.opener
lemma openers_def (π : OrderedSetPartition n k) : π.openers = Finset.univ.image π.opener := rfl

/-- Set $\mathrm{clos}\,\pi$ of block closers of `π`. -/
def closers (π : OrderedSetPartition n k) : Finset ℕ := Finset.univ.image π.closer
lemma closers_def (π : OrderedSetPartition n k) : π.closers = Finset.univ.image π.closer := rfl

lemma openers_subset_Icc (π : OrderedSetPartition n k) : π.openers ⊆ Finset.Icc 1 n := by
  intro x hx; rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩; exact π.opener_mem_Icc b

lemma closers_subset_Icc (π : OrderedSetPartition n k) : π.closers ⊆ Finset.Icc 1 n := by
  intro x hx; rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩; exact π.closer_mem_Icc b

/-- Coordinate statistic $ros_i\,\pi$ counting openers $j < i$ strictly right of `block(i)`. -/
def rosCoord (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ℕ :=
  #(π.openers.attach.filter fun j ↦
    j.1 < i ∧ π.blockOf i hi < π.blockOf j.1 (π.openers_subset_Icc j.2))
/-- Coordinate statistic $rob_i\,\pi$ counting openers $j > i$ strictly right of `block(i)`. -/
def robCoord (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ℕ :=
  #(π.openers.attach.filter fun j ↦
    i < j.1 ∧ π.blockOf i hi < π.blockOf j.1 (π.openers_subset_Icc j.2))
/-- Coordinate statistic $rcs_i\,\pi$ counting closers $j < i$ strictly right of `block(i)`. -/
def rcsCoord (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ℕ :=
  #(π.closers.attach.filter fun j ↦
    j.1 < i ∧ π.blockOf i hi < π.blockOf j.1 (π.closers_subset_Icc j.2))
/-- Coordinate statistic $rcb_i\,\pi$ counting closers $j > i$ strictly right of `block(i)`. -/
def rcbCoord (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ℕ :=
  #(π.closers.attach.filter fun j ↦
    i < j.1 ∧ π.blockOf i hi < π.blockOf j.1 (π.closers_subset_Icc j.2))
/-- Coordinate statistic $los_i\,\pi$ counting openers $j < i$ strictly left of `block(i)`. -/
def losCoord (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ℕ :=
  #(π.openers.attach.filter fun j ↦
    j.1 < i ∧ π.blockOf j.1 (π.openers_subset_Icc j.2) < π.blockOf i hi)
/-- Coordinate statistic $lob_i\,\pi$ counting openers $j > i$ strictly left of `block(i)`. -/
def lobCoord (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ℕ :=
  #(π.openers.attach.filter fun j ↦
    i < j.1 ∧ π.blockOf j.1 (π.openers_subset_Icc j.2) < π.blockOf i hi)
/-- Coordinate statistic $lcs_i\,\pi$ counting closers $j < i$ strictly left of `block(i)`. -/
def lcsCoord (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ℕ :=
  #(π.closers.attach.filter fun j ↦
    j.1 < i ∧ π.blockOf j.1 (π.closers_subset_Icc j.2) < π.blockOf i hi)
/-- Coordinate statistic $lcb_i\,\pi$ counting closers $j > i$ strictly left of `block(i)`. -/
def lcbCoord (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ℕ :=
  #(π.closers.attach.filter fun j ↦
    i < j.1 ∧ π.blockOf j.1 (π.closers_subset_Icc j.2) < π.blockOf i hi)
/-- Coordinate statistic $rsb_i\,\pi$ counting blocks right of `block(i)` bracketing `i`. -/
def rsbCoord (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ℕ :=
  #(Finset.univ.filter fun b : Fin k ↦ π.blockOf i hi < b ∧ π.opener b < i ∧ i < π.closer b)
/-- Coordinate statistic $lsb_i\,\pi$ counting blocks left of `block(i)` bracketing `i`. -/
def lsbCoord (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ℕ :=
  #(Finset.univ.filter fun b : Fin k ↦ b < π.blockOf i hi ∧ π.opener b < i ∧ i < π.closer b)

/-- Steingrímsson right-opener-smaller statistic $ros\,\pi = \sum_{i = 1}^n ros_i\,\pi$. -/
def ros (π : OrderedSetPartition n k) : ℕ := ∑ i ∈ (Finset.Icc 1 n).attach, π.rosCoord i.1 i.2
lemma ros_def (π : OrderedSetPartition n k) :
    π.ros = ∑ i ∈ (Finset.Icc 1 n).attach, π.rosCoord i.1 i.2 := rfl
/-- Steingrímsson right-opener-bigger statistic $rob\,\pi = \sum_{i = 1}^n rob_i\,\pi$. -/
def rob (π : OrderedSetPartition n k) : ℕ := ∑ i ∈ (Finset.Icc 1 n).attach, π.robCoord i.1 i.2
lemma rob_def (π : OrderedSetPartition n k) :
    π.rob = ∑ i ∈ (Finset.Icc 1 n).attach, π.robCoord i.1 i.2 := rfl
/-- Steingrímsson right-closer-smaller statistic $rcs\,\pi = \sum_{i = 1}^n rcs_i\,\pi$. -/
def rcs (π : OrderedSetPartition n k) : ℕ := ∑ i ∈ (Finset.Icc 1 n).attach, π.rcsCoord i.1 i.2
lemma rcs_def (π : OrderedSetPartition n k) :
    π.rcs = ∑ i ∈ (Finset.Icc 1 n).attach, π.rcsCoord i.1 i.2 := rfl
/-- Steingrímsson right-closer-bigger statistic $rcb\,\pi = \sum_{i = 1}^n rcb_i\,\pi$. -/
def rcb (π : OrderedSetPartition n k) : ℕ := ∑ i ∈ (Finset.Icc 1 n).attach, π.rcbCoord i.1 i.2
lemma rcb_def (π : OrderedSetPartition n k) :
    π.rcb = ∑ i ∈ (Finset.Icc 1 n).attach, π.rcbCoord i.1 i.2 := rfl
/-- Steingrímsson left-opener-smaller statistic $los\,\pi = \sum_{i = 1}^n los_i\,\pi$. -/
def los (π : OrderedSetPartition n k) : ℕ := ∑ i ∈ (Finset.Icc 1 n).attach, π.losCoord i.1 i.2
lemma los_def (π : OrderedSetPartition n k) :
    π.los = ∑ i ∈ (Finset.Icc 1 n).attach, π.losCoord i.1 i.2 := rfl
/-- Steingrímsson left-opener-bigger statistic $lob\,\pi = \sum_{i = 1}^n lob_i\,\pi$. -/
def lob (π : OrderedSetPartition n k) : ℕ := ∑ i ∈ (Finset.Icc 1 n).attach, π.lobCoord i.1 i.2
lemma lob_def (π : OrderedSetPartition n k) :
    π.lob = ∑ i ∈ (Finset.Icc 1 n).attach, π.lobCoord i.1 i.2 := rfl
/-- Steingrímsson left-closer-smaller statistic $lcs\,\pi = \sum_{i = 1}^n lcs_i\,\pi$. -/
def lcs (π : OrderedSetPartition n k) : ℕ := ∑ i ∈ (Finset.Icc 1 n).attach, π.lcsCoord i.1 i.2
lemma lcs_def (π : OrderedSetPartition n k) :
    π.lcs = ∑ i ∈ (Finset.Icc 1 n).attach, π.lcsCoord i.1 i.2 := rfl
/-- Steingrímsson left-closer-bigger statistic $lcb\,\pi = \sum_{i = 1}^n lcb_i\,\pi$. -/
def lcb (π : OrderedSetPartition n k) : ℕ := ∑ i ∈ (Finset.Icc 1 n).attach, π.lcbCoord i.1 i.2
lemma lcb_def (π : OrderedSetPartition n k) :
    π.lcb = ∑ i ∈ (Finset.Icc 1 n).attach, π.lcbCoord i.1 i.2 := rfl
/-- Steingrímsson right-smaller-bigger statistic $rsb\,\pi = \sum_{i = 1}^n rsb_i\,\pi$. -/
def rsb (π : OrderedSetPartition n k) : ℕ := ∑ i ∈ (Finset.Icc 1 n).attach, π.rsbCoord i.1 i.2
lemma rsb_def (π : OrderedSetPartition n k) :
    π.rsb = ∑ i ∈ (Finset.Icc 1 n).attach, π.rsbCoord i.1 i.2 := rfl
/-- Steingrímsson left-smaller-bigger statistic $lsb\,\pi = \sum_{i = 1}^n lsb_i\,\pi$. -/
def lsb (π : OrderedSetPartition n k) : ℕ := ∑ i ∈ (Finset.Icc 1 n).attach, π.lsbCoord i.1 i.2
lemma lsb_def (π : OrderedSetPartition n k) :
    π.lsb = ∑ i ∈ (Finset.Icc 1 n).attach, π.lsbCoord i.1 i.2 := rfl
/-- Shifted Euler--Mahonian statistic $\mathrm{ROS}\,\pi = ros\,\pi + \binom{k}{2}$. -/
def capROS (π : OrderedSetPartition n k) : ℕ := π.ros + k.choose 2
lemma capROS_def (π : OrderedSetPartition n k) : π.capROS = π.ros + k.choose 2 := rfl
/-- Shifted Euler--Mahonian statistic $\mathrm{RCB}\,\pi = rcb\,\pi + \binom{k}{2}$. -/
def capRCB (π : OrderedSetPartition n k) : ℕ := π.rcb + k.choose 2
lemma capRCB_def (π : OrderedSetPartition n k) : π.capRCB = π.rcb + k.choose 2 := rfl
/-- Shifted Euler--Mahonian statistic $\mathrm{LOS}\,\pi = los\,\pi + \binom{k}{2}$. -/
def capLOS (π : OrderedSetPartition n k) : ℕ := π.los + k.choose 2
lemma capLOS_def (π : OrderedSetPartition n k) : π.capLOS = π.los + k.choose 2 := rfl
/-- Shifted Euler--Mahonian statistic $\mathrm{LCB}\,\pi = lcb\,\pi + \binom{k}{2}$. -/
def capLCB (π : OrderedSetPartition n k) : ℕ := π.lcb + k.choose 2
lemma capLCB_def (π : OrderedSetPartition n k) : π.capLCB = π.lcb + k.choose 2 := rfl
end SteingrimssonStats

/-- Benchmark ordered set partition $\pi = 47/3/159/68/2 \in O\Pi_{9,5}$. -/
def examplePartition : OrderedSetPartition 9 5 where
  blocks := ![{4, 7}, {3}, {1, 5, 9}, {6, 8}, {2}]
  nonempty := by decide
  pairwiseDisjoint i j hij := by revert i j hij; decide
  biUnion_eq := by decide

/-- Benchmark verification $ros(47/3/159/68/2) = 14$. -/
theorem ros_examplePartition : examplePartition.ros = 14 := by decide

/-- Benchmark verification $los(47/3/159/68/2) = 11$. -/
theorem los_examplePartition : examplePartition.los = 11 := by decide

/-! ### 4. Block-Index Reformulations and Symmetries (Reversal and Complement) -/

private lemma card_attach_image_filter_eq {n k : ℕ} (π : OrderedSetPartition n k)
    (f : Fin k → ℕ) (hf : Function.Injective f) (hsub : Finset.univ.image f ⊆ Finset.Icc 1 n)
    (hblk : ∀ b : Fin k,
      π.blockOf (f b) (hsub (Finset.mem_image_of_mem f (Finset.mem_univ b))) = b)
    (P : ℕ → Fin k → Prop) [∀ x b, Decidable (P x b)] :
    #((Finset.univ.image f).attach.filter fun j ↦ P j.1 (π.blockOf j.1 (hsub j.2))) =
      #(Finset.univ.filter fun b : Fin k ↦ P (f b) b) := by
  refine (Finset.card_nbij (fun b : Fin k ↦
    (⟨f b, Finset.mem_image_of_mem f (Finset.mem_univ b)⟩ : {x // x ∈ Finset.univ.image f}))
    ?_ (fun _ _ _ _ h ↦ hf (congrArg Subtype.val h)) ?_).symm
  · intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
      by simpa [hblk b] using (Finset.mem_filter.mp hb).2⟩
  · rintro ⟨x, hx⟩ hxf
    rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
    have hbP := (Finset.mem_filter.mp hxf).2; rw [hblk b] at hbP
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbP⟩, rfl⟩

section BlockCountLemmas
variable {n k : ℕ}

lemma rosCoord_eq_card_blocks (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
    π.rosCoord i hi = #(Finset.univ.filter fun b : Fin k ↦ π.opener b < i ∧ π.blockOf i hi < b) :=
  card_attach_image_filter_eq π π.opener π.opener_injective π.openers_subset_Icc π.blockOf_opener
    (fun x b ↦ x < i ∧ π.blockOf i hi < b)
lemma robCoord_eq_card_blocks (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
    π.robCoord i hi = #(Finset.univ.filter fun b : Fin k ↦ i < π.opener b ∧ π.blockOf i hi < b) :=
  card_attach_image_filter_eq π π.opener π.opener_injective π.openers_subset_Icc π.blockOf_opener
    (fun x b ↦ i < x ∧ π.blockOf i hi < b)
lemma rcsCoord_eq_card_blocks (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
    π.rcsCoord i hi = #(Finset.univ.filter fun b : Fin k ↦ π.closer b < i ∧ π.blockOf i hi < b) :=
  card_attach_image_filter_eq π π.closer π.closer_injective π.closers_subset_Icc π.blockOf_closer
    (fun x b ↦ x < i ∧ π.blockOf i hi < b)
lemma rcbCoord_eq_card_blocks (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
    π.rcbCoord i hi = #(Finset.univ.filter fun b : Fin k ↦ i < π.closer b ∧ π.blockOf i hi < b) :=
  card_attach_image_filter_eq π π.closer π.closer_injective π.closers_subset_Icc π.blockOf_closer
    (fun x b ↦ i < x ∧ π.blockOf i hi < b)
lemma losCoord_eq_card_blocks (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
    π.losCoord i hi = #(Finset.univ.filter fun b : Fin k ↦ π.opener b < i ∧ b < π.blockOf i hi) :=
  card_attach_image_filter_eq π π.opener π.opener_injective π.openers_subset_Icc π.blockOf_opener
    (fun x b ↦ x < i ∧ b < π.blockOf i hi)
lemma lcbCoord_eq_card_blocks (π : OrderedSetPartition n k) (i : ℕ) (hi : i ∈ Finset.Icc 1 n) :
    π.lcbCoord i hi = #(Finset.univ.filter fun b : Fin k ↦ i < π.closer b ∧ b < π.blockOf i hi) :=
  card_attach_image_filter_eq π π.closer π.closer_injective π.closers_subset_Icc π.blockOf_closer
    (fun x b ↦ i < x ∧ b < π.blockOf i hi)

end BlockCountLemmas

/-- Block-order reversal involution sending $B_1 / \cdots / B_k$ to $B_k / \cdots / B_1$. -/
def reverseBlocks {n k : ℕ} (π : OrderedSetPartition n k) : OrderedSetPartition n k where
  blocks j := π.blocks j.rev
  nonempty j := π.nonempty j.rev
  pairwiseDisjoint i j hij := π.pairwiseDisjoint (Fin.rev_injective.ne hij)
  biUnion_eq := by
    rw [← π.biUnion_eq]; ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.rev, hj⟩, fun ⟨j, hj⟩ ↦ ⟨j.rev, by simpa using hj⟩⟩

@[simp, grind =] lemma reverseBlocks_blocks {n k : ℕ} (π : OrderedSetPartition n k) (j : Fin k) :
    π.reverseBlocks.blocks j = π.blocks j.rev := rfl

@[simp, grind =] lemma reverseBlocks_reverseBlocks {n k : ℕ} (π : OrderedSetPartition n k) :
    π.reverseBlocks.reverseBlocks = π := by ext j x; simp

/-- Block-order reversal as a self-equivalence of $O\Pi_{n,k}$. -/
def reverseBlocksEquiv (n k : ℕ) : OrderedSetPartition n k ≃ OrderedSetPartition n k :=
  ⟨reverseBlocks, reverseBlocks, reverseBlocks_reverseBlocks, reverseBlocks_reverseBlocks⟩
@[simp, grind =] lemma reverseBlocksEquiv_apply (n k : ℕ) (π : OrderedSetPartition n k) :
    reverseBlocksEquiv n k π = π.reverseBlocks := rfl
@[simp, grind =] lemma opener_reverseBlocks {n k : ℕ} (π : OrderedSetPartition n k) (j : Fin k) :
    π.reverseBlocks.opener j = π.opener j.rev := rfl
@[simp, grind =] lemma closer_reverseBlocks {n k : ℕ} (π : OrderedSetPartition n k) (j : Fin k) :
    π.reverseBlocks.closer j = π.closer j.rev := rfl
@[simp, grind =] lemma blockOf_reverseBlocks {n k : ℕ} (π : OrderedSetPartition n k) (x : ℕ)
    (hx : x ∈ Finset.Icc 1 n) : π.reverseBlocks.blockOf x hx = (π.blockOf x hx).rev := by
  rw [blockOf_eq_iff, reverseBlocks_blocks, Fin.rev_rev]; exact π.mem_blocks_blockOf x hx

private lemma card_filter_rev_eq {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    #(Finset.univ.filter fun b : Fin k ↦ P b.rev) = #(Finset.univ.filter P) :=
  Finset.card_nbij Fin.rev
    (fun _ hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
    (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun b hb ↦ ⟨b.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using (Finset.mem_filter.mp hb).2⟩, Fin.rev_rev b⟩)

private lemma lt_rev_iff_rev_lt {k : ℕ} (a b : Fin k) : b < a.rev ↔ a < b.rev := by
  simp [Fin.lt_def, Fin.val_rev]; omega

@[simp, grind =] lemma los_reverseBlocks {n k : ℕ} (π : OrderedSetPartition n k) :
    π.reverseBlocks.los = π.ros := by
  rw [los_def, ros_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [losCoord_eq_card_blocks, rosCoord_eq_card_blocks,
    ← card_filter_rev_eq fun b ↦ π.opener b < i.1 ∧ π.blockOf i.1 i.2 < b]
  congr 1; ext b
  simp only [Finset.mem_filter, opener_reverseBlocks, blockOf_reverseBlocks, lt_rev_iff_rev_lt]

@[simp, grind =] lemma lcb_reverseBlocks {n k : ℕ} (π : OrderedSetPartition n k) :
    π.reverseBlocks.lcb = π.rcb := by
  rw [lcb_def, rcb_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lcbCoord_eq_card_blocks, rcbCoord_eq_card_blocks,
    ← card_filter_rev_eq fun b ↦ i.1 < π.closer b ∧ π.blockOf i.1 i.2 < b]
  congr 1; ext b
  simp only [Finset.mem_filter, closer_reverseBlocks, blockOf_reverseBlocks, lt_rev_iff_rev_lt]

@[simp, grind =] lemma capLOS_reverseBlocks {n k : ℕ} (π : OrderedSetPartition n k) :
    π.reverseBlocks.capLOS = π.capROS := by simp [capLOS_def, capROS_def]

@[simp, grind =] lemma capLCB_reverseBlocks {n k : ℕ} (π : OrderedSetPartition n k) :
    π.reverseBlocks.capLCB = π.capRCB := by simp [capLCB_def, capRCB_def]

/-- Letter-complement involution $\pi^c$ replacing each `x ∈ {1, ..., n}` with `n + 1 - x`. -/
def complement {n k : ℕ} (π : OrderedSetPartition n k) : OrderedSetPartition n k where
  blocks j := (π.blocks j).image fun x ↦ n + 1 - x
  nonempty j := (π.nonempty j).image _
  pairwiseDisjoint i j hij := by
    dsimp only; rw [Finset.disjoint_left]; intro y hyi hyj
    rcases Finset.mem_image.mp hyi with ⟨xi, hxi, rfl⟩
    rcases Finset.mem_image.mp hyj with ⟨xj, hxj, heq⟩
    have := Finset.mem_Icc.mp (π.subset_Icc i hxi)
    have := Finset.mem_Icc.mp (π.subset_Icc j hxj)
    obtain rfl : xi = xj := by omega
    exact Finset.disjoint_left.mp (π.pairwiseDisjoint hij) hxi hxj
  biUnion_eq := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc]
    refine ⟨fun ⟨j, x, hx, hxy⟩ ↦ by have := Finset.mem_Icc.mp (π.subset_Icc j hx); omega,
      fun ⟨hy1, hyn⟩ ↦ ?_⟩
    have hxIcc : n + 1 - y ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← π.biUnion_eq, Finset.mem_biUnion] at hxIcc
    rcases hxIcc with ⟨j, _, hxj⟩; exact ⟨j, n + 1 - y, hxj, by omega⟩

@[simp, grind =] lemma complement_blocks {n k : ℕ} (π : OrderedSetPartition n k) (j : Fin k) :
    π.complement.blocks j = (π.blocks j).image fun x ↦ n + 1 - x := rfl

@[simp, grind =] lemma complement_complement {n k : ℕ} (π : OrderedSetPartition n k) :
    π.complement.complement = π := by
  ext j x; simp only [complement_blocks, Finset.mem_image]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have := Finset.mem_Icc.mp (π.subset_Icc j hz); convert hz using 1; omega
  · have := Finset.mem_Icc.mp (π.subset_Icc j hx); exact ⟨n + 1 - x, ⟨x, hx, rfl⟩, by omega⟩

/-- Letter complement $\pi \mapsto \pi^c$ as a self-equivalence of $O\Pi_{n,k}$. -/
def complementEquiv (n k : ℕ) : OrderedSetPartition n k ≃ OrderedSetPartition n k :=
  ⟨complement, complement, complement_complement, complement_complement⟩

@[simp, grind =] lemma complementEquiv_apply (n k : ℕ) (π : OrderedSetPartition n k) :
    complementEquiv n k π = π.complement := rfl

@[simp, grind =] lemma closer_complement {n k : ℕ} (π : OrderedSetPartition n k) (j : Fin k) :
    π.complement.closer j = n + 1 - π.opener j := by
  refine le_antisymm ?_
    (π.complement.le_closer_of_mem (Finset.mem_image_of_mem (fun x ↦ n + 1 - x) (π.opener_mem j)))
  rw [closer_def, Finset.max'_le_iff]; intro y hy; rw [complement_blocks] at hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  have := π.opener_le_of_mem hx; omega

lemma blockOf_complement_sub {n k : ℕ} (π : OrderedSetPartition n k) {x : ℕ}
    (hx : x ∈ Finset.Icc 1 n) (hcx : n + 1 - x ∈ Finset.Icc 1 n) :
    π.complement.blockOf (n + 1 - x) hcx = π.blockOf x hx := by
  rw [blockOf_eq_iff, complement_blocks]
  exact Finset.mem_image_of_mem (fun y ↦ n + 1 - y) (π.mem_blocks_blockOf x hx)

private lemma sum_attach_Icc_complement {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f g : (x : ℕ) → x ∈ Finset.Icc 1 n → M)
    (hfg : ∀ (x : ℕ) (hx : x ∈ Finset.Icc 1 n) (hcx : n + 1 - x ∈ Finset.Icc 1 n),
      f (n + 1 - x) hcx = g x hx) :
    ∑ i ∈ (Finset.Icc 1 n).attach, f i.1 i.2 = ∑ i ∈ (Finset.Icc 1 n).attach, g i.1 i.2 := by
  refine (Finset.sum_nbij (fun i : {x // x ∈ Finset.Icc 1 n} ↦
    (⟨n + 1 - i.1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp i.2; omega,
      by have := Finset.mem_Icc.mp i.2; omega⟩⟩ : {x // x ∈ Finset.Icc 1 n}))
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ (fun ⟨x, hx⟩ _ ↦ (hfg x hx _).symm)).symm
  · rintro ⟨x₁, hx₁⟩ _ ⟨x₂, hx₂⟩ _ h
    have := Finset.mem_Icc.mp hx₁; have := Finset.mem_Icc.mp hx₂
    have heq : n + 1 - x₁ = n + 1 - x₂ := Subtype.mk.inj h
    exact Subtype.ext (by change x₁ = x₂; omega)
  · rintro ⟨y, hy⟩ _; have := Finset.mem_Icc.mp hy
    exact ⟨⟨n + 1 - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_attach _ _,
      Subtype.ext (by change n + 1 - (n + 1 - y) = y; omega)⟩

/-- Complement identity $rcb\,\pi^c = ros\,\pi$ on ordered set partitions. -/
@[simp, grind =] theorem rcb_complement {n k : ℕ} (π : OrderedSetPartition n k) :
    π.complement.rcb = π.ros := by
  rw [rcb_def, ros_def]
  refine sum_attach_Icc_complement n π.complement.rcbCoord π.rosCoord fun x hx hcx ↦ ?_
  have := Finset.mem_Icc.mp hx
  rw [rcbCoord_eq_card_blocks, rosCoord_eq_card_blocks, blockOf_complement_sub π hx hcx]
  congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, closer_complement]
  have := Finset.mem_Icc.mp (π.opener_mem_Icc b); omega

/-- Complement identity $rcs\,\pi^c = rob\,\pi$ on ordered set partitions. -/
@[simp, grind =] theorem rcs_complement {n k : ℕ} (π : OrderedSetPartition n k) :
    π.complement.rcs = π.rob := by
  rw [rcs_def, rob_def]
  refine sum_attach_Icc_complement n π.complement.rcsCoord π.robCoord fun x hx hcx ↦ ?_
  have := Finset.mem_Icc.mp hx
  rw [rcsCoord_eq_card_blocks, robCoord_eq_card_blocks, blockOf_complement_sub π hx hcx]
  congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, closer_complement]
  have := Finset.mem_Icc.mp (π.opener_mem_Icc b); omega

@[simp, grind =] lemma capRCB_complement {n k : ℕ} (π : OrderedSetPartition n k) :
    π.complement.capRCB = π.capROS := by simp [capRCB_def, capROS_def]

end OrderedSetPartition

end Papers.arxiv_2404_14439
