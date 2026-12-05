module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barría, "Hyperspaces of the
   double arrow", arXiv:2404.13741, https://arxiv.org/abs/2404.13741. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Order.Hom.Basic
public import Papers.arxiv_2404_13741.IntervalQuotients

import all Papers.arxiv_2404_13741.Defs

/-!
# Clopen Structure of the Double Arrow and Homogeneity of $\mathcal{C}_m(\mathbb{A})$
(Section 4, Part 2)

This module formalizes lines 264–284 of Section 4 of Sebastián Barría,
*Hyperspaces of the double arrow* (`arXiv:2404.13741v1`):

- **Clopen intervals and affine homeomorphisms of $\mathbb{A}$**: Basic clopen intervals
  $[\langle a, 1 \rangle, \langle b, 0 \rangle] \subseteq \mathbb{A}$ for $0 \le a < b \le 1$
  (`DoubleArrow.clopenInterval`), their clopenness (`DoubleArrow.isClopen_clopenInterval`),
  order isomorphism and homeomorphism to $\mathbb{A}$ (`DoubleArrow.clopenIntervalOrderIso`,
  `DoubleArrow.clopenIntervalHomeomorph`), and topological basis property
  (`DoubleArrow.isTopologicalBasis_clopenInterval`).
- **Proposition 4.5 (`\label{basiclema}`, `[BM23, Proposition 2.2]`)**: Every monotone continuous
  function $h \colon \mathbb{A} \to \mathbb{A}$ (and more generally every continuous function
  $h \colon \mathbb{A} \to \mathbb{A}$ on any basic clopen interval) restricts to a basic clopen
  subinterval $J$ on which $h$ is either constant or strictly monotone
  (`DoubleArrow.exists_clopenInterval_const_or_strictMonoOn_of_monotone`,
  `DoubleArrow.exists_clopenInterval_const_or_strictMonoOn`).
- **Proposition 4.6 (`\label{clopensubsets}`, `[BM23, Proposition 3.2]`)**: Every nonempty clopen
  subset $U \subseteq \mathbb{A}^m$ is homeomorphic to $\mathbb{A}^m$
  (`DoubleArrow.nonempty_homeomorph_pi_of_isClopen`).
- **Lemma 4.7**: For $m \ge 1$, if $\mathcal{C}_m(\mathbb{A})$ is topologically homogeneous, then
  $\mathcal{C}_m(\mathbb{A})$ and $\Delta_{2m}(\mathbb{A})/{\approx}$ are homeomorphic to
  $\mathbb{A}^{2m}$ (`nonempty_homeomorph_pi_of_isTopologicallyHomogeneous_cm`,
  `nonempty_intervalQuotient_homeomorph_pi_of_isTopologicallyHomogeneous_cm`).
-/

public noncomputable section

namespace Papers.arxiv_2404_13741

open Filter Function Set Topology TopologicalSpace
open scoped DoubleArrow

/-! ### 1. Basic Clopen Intervals and Affine Homeomorphisms of $\mathbb{A}$ -/

namespace DoubleArrow

private lemma flipHomeomorph_mem_Icc (p : DoubleArrow) :
    SplitInterval.flipHomeomorph p.1 ∈ Set.Icc doubleArrowBot doubleArrowTop := by
  have hbot : SplitInterval.flipHomeomorph doubleArrowTop = doubleArrowBot := by
    ext <;> simp [doubleArrowBot_def, doubleArrowTop_def]
  have htop : SplitInterval.flipHomeomorph doubleArrowBot = doubleArrowTop := by
    ext <;> simp [doubleArrowBot_def, doubleArrowTop_def]
  exact ⟨le_of_eq_of_le hbot.symm (SplitInterval.flipHomeomorph_le_iff.mpr p.2.2),
    le_of_le_of_eq (SplitInterval.flipHomeomorph_le_iff.mpr p.2.1) htop⟩

/-- The order-reversing self-homeomorphism
$\langle t, r \rangle \mapsto \langle 1 - t, 1 - r \rangle$ of the double arrow space
$\mathbb{A}$. -/
def flipHomeomorph : DoubleArrow ≃ₜ DoubleArrow where
  toFun p := ⟨SplitInterval.flipHomeomorph p.1, flipHomeomorph_mem_Icc p⟩
  invFun p := ⟨SplitInterval.flipHomeomorph p.1, flipHomeomorph_mem_Icc p⟩
  left_inv p := Subtype.ext (SplitInterval.flipHomeomorph_flipHomeomorph p.1)
  right_inv p := Subtype.ext (SplitInterval.flipHomeomorph_flipHomeomorph p.1)
  continuous_toFun :=
    (SplitInterval.flipHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (SplitInterval.flipHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _

@[simp]
lemma flipHomeomorph_lt_iff {p q : DoubleArrow} :
    flipHomeomorph p < flipHomeomorph q ↔ q < p :=
  SplitInterval.flipHomeomorph_lt_iff

@[simp]
lemma flipHomeomorph_le_iff {p q : DoubleArrow} :
    flipHomeomorph p ≤ flipHomeomorph q ↔ q ≤ p :=
  SplitInterval.flipHomeomorph_le_iff

/-- A basic clopen interval $[\langle a, 1 \rangle, \langle b, 0 \rangle]$ in the double arrow
space $\mathbb{A}$ for $a, b \in [0, 1]$ with $a < b$ (Section 2, p. 2; Section 4, p. 5). -/
def clopenInterval (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) : Set DoubleArrow :=
  Set.Icc (upper a (lt_of_lt_of_le hab b.2.2)) (lower b (lt_of_le_of_lt a.2.1 hab))

lemma clopenInterval_def (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) :
    clopenInterval a b hab =
      Set.Icc (upper a (lt_of_lt_of_le hab b.2.2)) (lower b (lt_of_le_of_lt a.2.1 hab)) := by
  rfl

scoped instance instOrderTopologyClopenInterval
    (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) :
    OrderTopology (clopenInterval a b hab) :=
  inferInstanceAs (OrderTopology (Set.Icc _ _))

theorem upper_lt_lower_of_lt {a b : Set.Icc (0 : ℝ) 1} (hab : (a : ℝ) < (b : ℝ)) :
    upper a (lt_of_lt_of_le hab b.2.2) < lower b (lt_of_le_of_lt a.2.1 hab) :=
  lt_iff.mpr (Or.inl hab)

theorem upper_le_lower_of_lt {a b : Set.Icc (0 : ℝ) 1} (hab : (a : ℝ) < (b : ℝ)) :
    upper a (lt_of_lt_of_le hab b.2.2) ≤ lower b (lt_of_le_of_lt a.2.1 hab) :=
  (upper_lt_lower_of_lt hab).le

theorem upper_mem_clopenInterval (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) :
    upper a (lt_of_lt_of_le hab b.2.2) ∈ clopenInterval a b hab :=
  ⟨le_rfl, upper_le_lower_of_lt hab⟩

theorem lower_mem_clopenInterval (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) :
    lower b (lt_of_le_of_lt a.2.1 hab) ∈ clopenInterval a b hab :=
  ⟨upper_le_lower_of_lt hab, le_rfl⟩

theorem clopenInterval_nonempty (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) :
    (clopenInterval a b hab).Nonempty :=
  ⟨upper a (lt_of_lt_of_le hab b.2.2), upper_mem_clopenInterval a b hab⟩

theorem isClopen_clopenInterval (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) :
    IsClopen (clopenInterval a b hab) :=
  isClopen_Icc_upper_lower a b (lt_of_lt_of_le hab b.2.2) (lt_of_le_of_lt a.2.1 hab)

theorem isOpen_clopenInterval (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) :
    IsOpen (clopenInterval a b hab) :=
  (isClopen_clopenInterval a b hab).isOpen

theorem isClosed_clopenInterval (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) :
    IsClosed (clopenInterval a b hab) :=
  (isClopen_clopenInterval a b hab).isClosed

@[simp]
theorem upper_zero : upper 0 zero_lt_one = (⊥ : DoubleArrow) := by ext <;> rfl

@[simp]
theorem lower_one : lower 1 zero_lt_one = (⊤ : DoubleArrow) := by ext <;> rfl

@[simp]
theorem clopenInterval_zero_one : clopenInterval 0 1 zero_lt_one = Set.univ := by
  rw [clopenInterval_def, upper_zero, lower_one, Icc_bot, Iic_top]

theorem upper_le_iff {a : Set.Icc (0 : ℝ) 1} (ha : (a : ℝ) < 1) {p : DoubleArrow} :
    upper a ha ≤ p ↔ (a : ℝ) < (p.coord : ℝ) ∨ p.coord = a ∧ p.side = true := by
  rw [le_iff, coord_upper, side_upper]
  have hb : (true ≤ p.side) ↔ p.side = true := by cases p.side <;> decide
  rw [hb, eq_comm (a := a)]; rfl

theorem le_lower_iff {b : Set.Icc (0 : ℝ) 1} (hb : (0 : ℝ) < (b : ℝ)) {p : DoubleArrow} :
    p ≤ lower b hb ↔ (p.coord : ℝ) < (b : ℝ) ∨ p.coord = b ∧ p.side = false := by
  rw [le_iff, coord_lower, side_lower]
  have hb' : (p.side ≤ false) ↔ p.side = false := by cases p.side <;> decide
  rw [hb']; rfl

theorem coord_le_of_le {p q : DoubleArrow} (h : p ≤ q) : p.coord ≤ q.coord :=
  (le_iff.mp h).elim le_of_lt fun h' ↦ h'.1.le

theorem coord_mem_Icc_of_mem_clopenInterval {a b : Set.Icc (0 : ℝ) 1} {hab : (a : ℝ) < (b : ℝ)}
    {p : DoubleArrow} (hp : p ∈ clopenInterval a b hab) :
    p.coord ∈ Set.Icc a b :=
  ⟨coord_le_of_le hp.1, coord_le_of_le hp.2⟩

theorem mem_clopenInterval_of_coord_mem_Ioo {a b : Set.Icc (0 : ℝ) 1} (hab : (a : ℝ) < (b : ℝ))
    {p : DoubleArrow} (ha : (a : ℝ) < (p.coord : ℝ)) (hb : (p.coord : ℝ) < (b : ℝ)) :
    p ∈ clopenInterval a b hab := by
  have h1 : upper a (lt_of_lt_of_le hab b.2.2) < p := by rw [lt_iff, coord_upper]; exact Or.inl ha
  have h2 : p < lower b (lt_of_le_of_lt a.2.1 hab) := by rw [lt_iff, coord_lower]; exact Or.inl hb
  exact ⟨h1.le, h2.le⟩

theorem clopenInterval_subset_clopenInterval {a₁ b₁ a₂ b₂ : Set.Icc (0 : ℝ) 1}
    (hab₁ : (a₁ : ℝ) < (b₁ : ℝ)) (hab₂ : (a₂ : ℝ) < (b₂ : ℝ))
    (ha : a₁ ≤ a₂) (hb : b₂ ≤ b₁) :
    clopenInterval a₂ b₂ hab₂ ⊆ clopenInterval a₁ b₁ hab₁ := by
  refine Icc_subset_Icc (le_iff.mpr ?_) (le_iff.mpr ?_)
  · exact (lt_or_eq_of_le ha).imp_right fun h ↦ ⟨h, le_rfl⟩
  · exact (lt_or_eq_of_le hb).imp_right fun h ↦ ⟨h, le_rfl⟩

private def affineCoord (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ))
    (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ),
    add_nonneg a.2.1 (mul_nonneg (sub_nonneg.mpr hab.le) t.2.1),
    by have := sub_nonneg.mpr hab.le; nlinarith [t.2.2, b.2.2]⟩

private lemma affineCoord_ge_left (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ))
    (t : Set.Icc (0 : ℝ) 1) : a ≤ affineCoord a b hab t :=
  Subtype.coe_le_coe.mp (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) t.2.1))

private lemma affineCoord_le_right (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ))
    (t : Set.Icc (0 : ℝ) 1) : affineCoord a b hab t ≤ b :=
  Subtype.coe_le_coe.mp <| by
    change (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ) ≤ (b : ℝ)
    have := sub_nonneg.mpr hab.le; nlinarith [t.2.2]

private lemma affineCoord_strictMono (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) :
    StrictMono (affineCoord a b hab) := fun t₁ t₂ ht ↦
  Subtype.coe_lt_coe.mp <|
    show (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t₁ : ℝ) < (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t₂ : ℝ) by
      have : (t₁ : ℝ) < (t₂ : ℝ) := ht; have := sub_pos.mpr hab; nlinarith

private lemma affineCoord_zero (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) :
    affineCoord a b hab 0 = a :=
  Subtype.ext (show (a : ℝ) + ((b : ℝ) - (a : ℝ)) * 0 = (a : ℝ) by ring)

private lemma affineCoord_one (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) :
    affineCoord a b hab 1 = b :=
  Subtype.ext (show (a : ℝ) + ((b : ℝ) - (a : ℝ)) * 1 = (b : ℝ) by ring)

private def invAffineCoord (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ))
    (s : Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc a b) : Set.Icc (0 : ℝ) 1 :=
  ⟨((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)),
    div_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right (Subtype.coe_le_coe.mpr hs.2) (a : ℝ))⟩

private lemma affineCoord_invAffineCoord (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ))
    (s : Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc a b) :
    affineCoord a b hab (invAffineCoord a b hab s hs) = s := by
  apply Subtype.ext
  change (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (((s : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) = (s : ℝ)
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne'), add_sub_cancel]

private lemma invAffineCoord_affineCoord (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ))
    (t : Set.Icc (0 : ℝ) 1) :
    invAffineCoord a b hab (affineCoord a b hab t)
      ⟨affineCoord_ge_left a b hab t, affineCoord_le_right a b hab t⟩ = t := by
  apply Subtype.ext
  change (((a : ℝ) + ((b : ℝ) - (a : ℝ)) * (t : ℝ)) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) = (t : ℝ)
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hab.ne')]

private def toClopenInterval (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ))
    (p : DoubleArrow) : clopenInterval a b hab :=
  let q : SplitInterval := SplitInterval.mk (affineCoord a b hab p.coord) p.side
  have hupper : (upper a (lt_of_lt_of_le hab b.2.2)).1 ≤ q := by
    rcases lt_or_eq_of_le p.coord.2.1 with hpos | hzero
    · have hpos' : (0 : Set.Icc (0 : ℝ) 1) < p.coord := hpos
      have hlt : a < affineCoord a b hab p.coord := by
        simpa only [affineCoord_zero a b hab] using affineCoord_strictMono a b hab hpos'
      rw [SplitInterval.le_iff]; exact Or.inl hlt
    · have hp0 : p.coord = 0 := Subtype.ext hzero.symm
      have hside : p.side = true := by
        have hbot : (⊥ : DoubleArrow) ≤ p := bot_le
        rw [le_iff, coord_bot, side_bot, hp0] at hbot
        exact hbot.elim (fun hlt ↦ (lt_irrefl _ hlt).elim) fun ⟨_, hs⟩ ↦
          by revert hs; cases p.side <;> decide
      exact SplitInterval.le_iff.mpr (Or.inr
        ⟨by change a = affineCoord a b hab p.coord; rw [hp0, affineCoord_zero],
         by change true ≤ p.side; rw [hside]⟩)
  have hlower : q ≤ (lower b (lt_of_le_of_lt a.2.1 hab)).1 := by
    rcases lt_or_eq_of_le p.coord.2.2 with hlt1 | hone
    · have hlt1' : p.coord < (1 : Set.Icc (0 : ℝ) 1) := hlt1
      have hlt : affineCoord a b hab p.coord < b := by
        simpa only [affineCoord_one a b hab] using affineCoord_strictMono a b hab hlt1'
      rw [SplitInterval.le_iff]; exact Or.inl hlt
    · have hp1 : p.coord = 1 := Subtype.ext hone
      have hside : p.side = false := by
        have htop : p ≤ (⊤ : DoubleArrow) := le_top
        rw [le_iff, coord_top, side_top, hp1] at htop
        exact htop.elim (fun hlt ↦ (lt_irrefl _ hlt).elim) fun ⟨_, hs⟩ ↦
          by revert hs; cases p.side <;> decide
      exact SplitInterval.le_iff.mpr (Or.inr
        ⟨by change affineCoord a b hab p.coord = b; rw [hp1, affineCoord_one],
         by change p.side ≤ false; rw [hside]⟩)
  ⟨⟨q, (upper a (lt_of_lt_of_le hab b.2.2)).2.1.trans hupper,
      hlower.trans (lower b (lt_of_le_of_lt a.2.1 hab)).2.2⟩, hupper, hlower⟩

private def ofClopenInterval (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ))
    (x : clopenInterval a b hab) : DoubleArrow :=
  let hs := coord_mem_Icc_of_mem_clopenInterval x.2
  let t := invAffineCoord a b hab x.1.coord hs
  let q : SplitInterval := SplitInterval.mk t x.1.side
  have hbot : doubleArrowBot ≤ q := by
    rcases lt_or_eq_of_le hs.1 with hlt | heq
    · have hpos : (0 : Set.Icc (0 : ℝ) 1) < t :=
        div_pos (sub_pos.mpr (show (a : ℝ) < (x.1.coord : ℝ) from hlt)) (sub_pos.mpr hab)
      rw [doubleArrowBot_def, SplitInterval.le_iff]; exact Or.inl hpos
    · have hside : x.1.side = true :=
        ((upper_le_iff _).mp x.2.1).elim (fun hlt ↦ (lt_irrefl _ (heq.symm ▸ hlt)).elim) And.right
      have ht0 : t = 0 := Subtype.ext <| by
        change ((x.1.coord : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) = 0
        rw [← heq, sub_self, zero_div]
      rw [doubleArrowBot_def, SplitInterval.le_iff]; exact Or.inr ⟨ht0.symm, by simp [q, hside]⟩
  have htop : q ≤ doubleArrowTop := by
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · have hlt1 : t < (1 : Set.Icc (0 : ℝ) 1) := by
        change ((x.1.coord : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) < 1
        rw [div_lt_one (sub_pos.mpr hab)]
        exact sub_lt_sub_right (show (x.1.coord : ℝ) < (b : ℝ) from hlt) (a : ℝ)
      rw [doubleArrowTop_def, SplitInterval.le_iff]; exact Or.inl hlt1
    · have hside : x.1.side = false :=
        ((le_lower_iff _).mp x.2.2).elim (fun hlt ↦ (lt_irrefl _ (heq ▸ hlt)).elim) And.right
      have ht1 : t = 1 := Subtype.ext <| by
        change ((x.1.coord : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) = 1
        rw [heq, div_self (sub_ne_zero.mpr hab.ne')]
      rw [doubleArrowTop_def, SplitInterval.le_iff]; exact Or.inr ⟨ht1, by simp [q, hside]⟩
  ⟨q, hbot, htop⟩

/-- Every basic clopen interval $[\langle a, 1 \rangle, \langle b, 0 \rangle] \subseteq \mathbb{A}$
with $a < b$ is order-isomorphic to $\mathbb{A}$ via $t \mapsto (t - a)/(b - a)$. -/
def clopenIntervalOrderIso (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) :
    clopenInterval a b hab ≃o DoubleArrow where
  toFun := ofClopenInterval a b hab
  invFun := toClopenInterval a b hab
  left_inv x := Subtype.ext <| ext
    (affineCoord_invAffineCoord a b hab x.1.coord (coord_mem_Icc_of_mem_clopenInterval x.2)) rfl
  right_inv p := ext (invAffineCoord_affineCoord a b hab p.coord) rfl
  map_rel_iff' := by
    intro x y; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' : (toClopenInterval a b hab (ofClopenInterval a b hab x)).1 ≤
          (toClopenInterval a b hab (ofClopenInterval a b hab y)).1 :=
        (le_iff.mp h).elim (fun hlt ↦ le_iff.mpr (Or.inl (affineCoord_strictMono a b hab hlt)))
          fun ⟨heq, hside⟩ ↦ le_iff.mpr (Or.inr ⟨congrArg (affineCoord a b hab) heq, hside⟩)
      have hx : (toClopenInterval a b hab (ofClopenInterval a b hab x)).1 = x.1 :=
        ext (affineCoord_invAffineCoord a b hab x.1.coord
          (coord_mem_Icc_of_mem_clopenInterval x.2)) rfl
      have hy : (toClopenInterval a b hab (ofClopenInterval a b hab y)).1 = y.1 :=
        ext (affineCoord_invAffineCoord a b hab y.1.coord
          (coord_mem_Icc_of_mem_clopenInterval y.2)) rfl
      rwa [hx, hy] at h'
    · rcases le_iff.mp (Subtype.mk_le_mk.mp h) with hlt | ⟨heq, hside⟩
      · have hlt' : (x.1.coord : ℝ) < (y.1.coord : ℝ) := hlt
        refine le_iff.mpr (Or.inl ?_)
        change ((x.1.coord : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) <
          ((y.1.coord : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
        exact div_lt_div_of_pos_right (sub_lt_sub_right hlt' (a : ℝ)) (sub_pos.mpr hab)
      · refine le_iff.mpr (Or.inr ⟨Subtype.ext ?_, hside⟩)
        change ((x.1.coord : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)) =
          ((y.1.coord : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
        rw [heq]

/-- Every basic clopen interval $[\langle a, 1 \rangle, \langle b, 0 \rangle] \subseteq \mathbb{A}$
with $a < b$ is homeomorphic to $\mathbb{A}$. -/
def clopenIntervalHomeomorph (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)) :
    clopenInterval a b hab ≃ₜ DoubleArrow :=
  (clopenIntervalOrderIso a b hab).toHomeomorph

/-- The family of all basic clopen intervals
$[\langle a, 1 \rangle, \langle b, 0 \rangle] \subseteq \mathbb{A}$ with $0 \le a < b \le 1$. -/
def clopenIntervals : Set (Set DoubleArrow) :=
  {I : Set DoubleArrow |
    ∃ (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)), I = clopenInterval a b hab}

/-- Every open neighborhood $U$ of $p \in \mathbb{A}$ contains a basic clopen interval
$[\langle a, 1 \rangle, \langle b, 0 \rangle] \subseteq U$ containing $p$,
where $a = p.\mathrm{coord}$ if $p \in \mathbb{A}_1$ and $b = p.\mathrm{coord}$ otherwise. -/
theorem exists_clopenInterval_subset_of_side {U : Set DoubleArrow} (hU : IsOpen U)
    {p : DoubleArrow} (hp : p ∈ U) :
    (p.side = true →
      ∃ (b : Set.Icc (0 : ℝ) 1) (hab : (p.coord : ℝ) < (b : ℝ)),
        p ∈ clopenInterval p.coord b hab ∧ clopenInterval p.coord b hab ⊆ U) ∧
    (p.side = false →
      ∃ (a : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (p.coord : ℝ)),
        p ∈ clopenInterval a p.coord hab ∧ clopenInterval a p.coord hab ⊆ U) := by
  refine ⟨fun htrue ↦ ?_, fun hfalse ↦ ?_⟩
  · have hp1 : (p.coord : ℝ) < 1 := coord_lt_one_of_side_eq_true p htrue
    obtain ⟨v, hpv, hvU⟩ :=
      exists_Ico_subset_of_mem_nhds (hU.mem_nhds hp) ⟨⊤, lt_iff.mpr (Or.inl hp1)⟩
    have hpcv : (p.coord : ℝ) < (v.coord : ℝ) := (lt_iff.mp hpv).elim id fun ⟨_, hs⟩ ↦
      (Bool.lt_irrefl _ ((htrue ▸ hs).trans_le (Bool.le_true _))).elim
    let b : Set.Icc (0 : ℝ) 1 := ⟨((p.coord : ℝ) + (v.coord : ℝ)) / 2,
      by linarith [p.coord.2.1, v.coord.2.1], by linarith [p.coord.2.2, v.coord.2.2]⟩
    have hab : (p.coord : ℝ) < (b : ℝ) := by
      change (p.coord : ℝ) < ((p.coord : ℝ) + (v.coord : ℝ)) / 2; linarith
    have hbv : (b : ℝ) < (v.coord : ℝ) := by
      change ((p.coord : ℝ) + (v.coord : ℝ)) / 2 < (v.coord : ℝ); linarith
    have hp_eq : p = upper p.coord (lt_of_lt_of_le hab b.2.2) := ext rfl htrue
    refine ⟨b, hab, ⟨hp_eq.ge, hp_eq.le.trans (upper_le_lower_of_lt hab)⟩,
      fun q hq ↦ hvU ⟨hp_eq.le.trans hq.1, hq.2.trans_lt (lt_iff.mpr (Or.inl hbv))⟩⟩
  · have hp0 : (0 : ℝ) < (p.coord : ℝ) := coord_pos_of_side_eq_false p hfalse
    obtain ⟨u, hup, huU⟩ :=
      exists_Ioc_subset_of_mem_nhds (hU.mem_nhds hp) ⟨⊥, lt_iff.mpr (Or.inl hp0)⟩
    have hucp : (u.coord : ℝ) < (p.coord : ℝ) := (lt_iff.mp hup).elim id fun ⟨_, hs⟩ ↦
      (Bool.lt_irrefl _ ((Bool.false_le _).trans_lt (hfalse ▸ hs))).elim
    let a : Set.Icc (0 : ℝ) 1 := ⟨((u.coord : ℝ) + (p.coord : ℝ)) / 2,
      by linarith [u.coord.2.1, p.coord.2.1], by linarith [u.coord.2.2, p.coord.2.2]⟩
    have hua : (u.coord : ℝ) < (a : ℝ) := by
      change (u.coord : ℝ) < ((u.coord : ℝ) + (p.coord : ℝ)) / 2; linarith
    have hab : (a : ℝ) < (p.coord : ℝ) := by
      change ((u.coord : ℝ) + (p.coord : ℝ)) / 2 < (p.coord : ℝ); linarith
    have hp_eq : p = lower p.coord (lt_of_le_of_lt a.2.1 hab) := ext rfl hfalse
    refine ⟨a, hab, ⟨(upper_le_lower_of_lt hab).trans hp_eq.ge, hp_eq.le⟩,
      fun q hq ↦ huU ⟨(lt_iff.mpr (Or.inl hua)).trans_le hq.1, hq.2.trans hp_eq.ge⟩⟩

/-- Every open neighborhood $U$ of $p \in \mathbb{A}$ contains a basic clopen interval
$[\langle a, 1 \rangle, \langle b, 0 \rangle] \subseteq U$ containing $p$. -/
theorem exists_clopenInterval_subset {U : Set DoubleArrow} (hU : IsOpen U)
    {p : DoubleArrow} (hp : p ∈ U) :
    ∃ (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)),
      p ∈ clopenInterval a b hab ∧ clopenInterval a b hab ⊆ U := by
  have h := exists_clopenInterval_subset_of_side hU hp; cases hside : p.side
  · obtain ⟨a, hab, hpI, hIU⟩ := h.2 hside; exact ⟨a, p.coord, hab, hpI, hIU⟩
  · obtain ⟨b, hab, hpI, hIU⟩ := h.1 hside; exact ⟨p.coord, b, hab, hpI, hIU⟩

/-- The basic clopen intervals $[\langle a, 1 \rangle, \langle b, 0 \rangle]$ ($0 \le a < b \le 1$)
form a topological basis of the double arrow space $\mathbb{A}$ (Section 2, p. 2). -/
theorem isTopologicalBasis_clopenInterval : IsTopologicalBasis clopenIntervals := by
  refine isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨a, b, hab, rfl⟩; exact isOpen_clopenInterval a b hab) fun p U hp hU ↦ ?_
  obtain ⟨a, b, hab, hpI, hIU⟩ := exists_clopenInterval_subset hU hp
  exact ⟨clopenInterval a b hab, ⟨a, b, hab, rfl⟩, hpI, hIU⟩

/-! ### 2. Proposition 4.5 (`\label{basiclema}`): Monotone and Continuous Maps on $\mathbb{A}$ -/

private lemma strictMonoOn_of_monotoneOn_of_not_const
    {h : DoubleArrow → DoubleArrow} (hcont : Continuous h)
    {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ))
    (hmono : MonotoneOn h (clopenInterval u v huv))
    (hnot_const : ∀ (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)),
      u ≤ a → b ≤ v →
      ¬ (∀ x ∈ clopenInterval a b hab, ∀ y ∈ clopenInterval a b hab, h x = h y)) :
    StrictMonoOn h (clopenInterval u v huv) := by
  intro p hp q hq hpq; refine lt_of_le_of_ne (hmono hp hq hpq.le) fun heq ↦ ?_
  set y : DoubleArrow := h p; have hq_y : h q = y := heq.symm
  have hIcc_const : ∀ z ∈ Set.Icc p q, h z = y := fun z hz ↦
    le_antisymm ((hmono ⟨hp.1.trans hz.1, hz.2.trans hq.2⟩ hq hz.2).trans_eq hq_y)
      (hmono hp ⟨hp.1.trans hz.1, hz.2.trans hq.2⟩ hz.1)
  rcases lt_iff.mp hpq with hlt | ⟨hcoord, hside⟩
  · have hlt' : (p.coord : ℝ) < (q.coord : ℝ) := hlt
    have hsub : clopenInterval p.coord q.coord hlt' ⊆ Set.Icc p q :=
      Icc_subset_Icc (le_iff.mpr (Or.inr ⟨rfl, Bool.le_true p.side⟩))
        (le_iff.mpr (Or.inr ⟨rfl, Bool.false_le q.side⟩))
    exact hnot_const p.coord q.coord hlt'
      (coord_mem_Icc_of_mem_clopenInterval hp).1 (coord_mem_Icc_of_mem_clopenInterval hq).2
      (fun x hx z hz ↦ (hIcc_const x (hsub hx)).trans (hIcc_const z (hsub hz)).symm)
  · have hps : p.side = false := by revert hside; cases p.side <;> cases q.side <;> decide
    have hqs : q.side = true := by revert hside; cases p.side <;> cases q.side <;> decide
    set c : Set.Icc (0 : ℝ) 1 := p.coord
    have huc : (u : ℝ) < (c : ℝ) := ((upper_le_iff _).mp hp.1).elim id fun ⟨_, hs⟩ ↦
      (Bool.false_ne_true (hps.symm.trans hs)).elim
    have hcv : (c : ℝ) < (v : ℝ) :=
      ((le_lower_iff _).mp hq.2).elim (fun hlt ↦ by simpa [c, hcoord] using hlt) fun ⟨_, hs⟩ ↦
        (Bool.false_ne_true (hs.symm.trans hqs)).elim
    cases hys : y.side
    · have hy0 : (0 : ℝ) < (y.coord : ℝ) := coord_pos_of_side_eq_false y hys
      have hV_open : IsOpen (h ⁻¹' Set.Iic y) := (ext rfl hys : y = lower y.coord hy0) ▸
        (isClopen_Iic_lower y.coord hy0).isOpen.preimage hcont
      obtain ⟨b₀, hqb₀, _, hb₀V⟩ :=
        (exists_clopenInterval_subset_of_side hV_open (show h q ≤ y from hq_y.le)).1 hqs
      let b : Set.Icc (0 : ℝ) 1 := min b₀ v
      have hcb : (c : ℝ) < (b : ℝ) := lt_min (by simpa [c, hcoord] using hqb₀) hcv
      have hconst_cb : ∀ z ∈ clopenInterval c b hcb, h z = y := fun z hz ↦ by
        have hzI : z ∈ clopenInterval u v huv :=
          clopenInterval_subset_clopenInterval huv hcb huc.le (min_le_right b₀ v) hz
        have hqz : q ≤ z := (ext hcoord.symm hqs : q = upper c _).le.trans hz.1
        have hz_b₀ : z ∈ clopenInterval q.coord b₀ hqb₀ :=
          ⟨by rw [le_iff, coord_upper, side_upper, hcoord.symm]; exact le_iff.mp hz.1,
           hz.2.trans <| le_iff.mpr <|
            (lt_or_eq_of_le (min_le_left b₀ v)).imp_right fun h ↦ ⟨h, le_rfl⟩⟩
        exact le_antisymm (hb₀V hz_b₀) (hq_y.symm.le.trans (hmono hq hzI hqz))
      exact hnot_const c b hcb huc.le (min_le_right b₀ v)
        (fun x hx z hz ↦ (hconst_cb x hx).trans (hconst_cb z hz).symm)
    · have hy1 : (y.coord : ℝ) < 1 := coord_lt_one_of_side_eq_true y hys
      have hV_open : IsOpen (h ⁻¹' Set.Ici y) := (ext rfl hys : y = upper y.coord hy1) ▸
        (isClopen_Ici_upper y.coord hy1).isOpen.preimage hcont
      obtain ⟨a₀, ha₀p, _, ha₀V⟩ :=
        (exists_clopenInterval_subset_of_side hV_open (show y ≤ h p from le_rfl)).2 hps
      let a : Set.Icc (0 : ℝ) 1 := max a₀ u
      have hac : (a : ℝ) < (c : ℝ) := max_lt ha₀p huc
      have hconst_ac : ∀ z ∈ clopenInterval a c hac, h z = y := fun z hz ↦ by
        have hzI : z ∈ clopenInterval u v huv :=
          clopenInterval_subset_clopenInterval huv hac (le_max_right a₀ u) hcv.le hz
        have hzp : z ≤ p := hz.2.trans (ext rfl hps : p = lower c _).ge
        have hz_a₀ : z ∈ clopenInterval a₀ c ha₀p :=
          clopenInterval_subset_clopenInterval ha₀p hac (le_max_left a₀ u) le_rfl hz
        exact le_antisymm (hmono hzI hp hzp) (ha₀V hz_a₀)
      exact hnot_const a c hac (le_max_right a₀ u) hcv.le
        (fun x hx z hz ↦ (hconst_ac x hx).trans (hconst_ac z hz).symm)

/-- For any continuous function $h \colon \mathbb{A} \to \mathbb{A}$ that is non-decreasing on a
basic clopen interval $I = [\langle u, 1 \rangle, \langle v, 0 \rangle]$, there exists a basic
clopen subinterval $J \subseteq I$ on which $h$ is either constant or strictly increasing. -/
theorem exists_clopenInterval_const_or_strictMonoOn_of_monotoneOn
    {h : DoubleArrow → DoubleArrow} (hcont : Continuous h)
    {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ))
    (hmono : MonotoneOn h (clopenInterval u v huv)) :
    ∃ (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)),
      u ≤ a ∧ b ≤ v ∧
      ((∀ x ∈ clopenInterval a b hab, ∀ y ∈ clopenInterval a b hab, h x = h y) ∨
       StrictMonoOn h (clopenInterval a b hab)) := by
  by_cases hconst : ∃ (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)),
      u ≤ a ∧ b ≤ v ∧ ∀ x ∈ clopenInterval a b hab, ∀ y ∈ clopenInterval a b hab, h x = h y
  · obtain ⟨a, b, hab, hua, hbv, hc⟩ := hconst; exact ⟨a, b, hab, hua, hbv, Or.inl hc⟩
  · exact ⟨u, v, huv, le_rfl, le_rfl, Or.inr <|
      strictMonoOn_of_monotoneOn_of_not_const hcont huv hmono
        fun a b hab hua hbv hc ↦ hconst ⟨a, b, hab, hua, hbv, hc⟩⟩

/-- For any continuous function $h \colon \mathbb{A} \to \mathbb{A}$ that is non-increasing on a
basic clopen interval $I = [\langle u, 1 \rangle, \langle v, 0 \rangle]$, there exists a basic
clopen subinterval $J \subseteq I$ on which $h$ is either constant or strictly decreasing. -/
theorem exists_clopenInterval_const_or_strictAntiOn_of_antitoneOn
    {h : DoubleArrow → DoubleArrow} (hcont : Continuous h)
    {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ))
    (hanti : AntitoneOn h (clopenInterval u v huv)) :
    ∃ (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)),
      u ≤ a ∧ b ≤ v ∧
      ((∀ x ∈ clopenInterval a b hab, ∀ y ∈ clopenInterval a b hab, h x = h y) ∨
       StrictAntiOn h (clopenInterval a b hab)) := by
  have hmono' : MonotoneOn (flipHomeomorph ∘ h) (clopenInterval u v huv) :=
    fun x hx y hy hxy ↦ flipHomeomorph_le_iff.mpr (hanti hx hy hxy)
  obtain ⟨a, b, hab, hua, hbv, hres⟩ :=
    exists_clopenInterval_const_or_strictMonoOn_of_monotoneOn
      (flipHomeomorph.continuous.comp hcont) huv hmono'
  refine ⟨a, b, hab, hua, hbv, hres.imp
    (fun hconst x hx y hy ↦ flipHomeomorph.injective (hconst x hx y hy))
    (fun hstrict x hx y hy hxy ↦ flipHomeomorph_lt_iff.mp (hstrict hx hy hxy))⟩

/-- **Proposition 4.5 (`\label{basiclema}`)** (`[BM23, Proposition 2.2]`, Section 4, p. 5):
Let $h \colon \mathbb{A} \to \mathbb{A}$ be a monotone continuous function. Then there is a basic
clopen interval $J = [\langle a, 1 \rangle, \langle b, 0 \rangle] \subseteq \mathbb{A}$ so that
either $h \restriction J$ is constant or $h \restriction J$ is strictly monotone. -/
theorem exists_clopenInterval_const_or_strictMonoOn_of_monotone
    {h : DoubleArrow → DoubleArrow} (hcont : Continuous h)
    (hmono : Monotone h ∨ Antitone h) :
    ∃ (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)),
      (∀ x ∈ clopenInterval a b hab, ∀ y ∈ clopenInterval a b hab, h x = h y) ∨
      StrictMonoOn h (clopenInterval a b hab) ∨
      StrictAntiOn h (clopenInterval a b hab) := by
  rcases hmono with hm | ha
  · obtain ⟨a, b, hab, -, -, hres⟩ :=
      exists_clopenInterval_const_or_strictMonoOn_of_monotoneOn hcont
        (u := 0) (v := 1) zero_lt_one (hm.monotoneOn _)
    exact ⟨a, b, hab, hres.imp_right Or.inl⟩
  · obtain ⟨a, b, hab, -, -, hres⟩ :=
      exists_clopenInterval_const_or_strictAntiOn_of_antitoneOn hcont
        (u := 0) (v := 1) zero_lt_one (ha.antitoneOn _)
    exact ⟨a, b, hab, hres.imp_right Or.inr⟩

private def iIooToLower {u v : Set.Icc (0 : ℝ) 1} (t : Set.Ioo (u : ℝ) (v : ℝ)) : DoubleArrow :=
  lower ⟨t.1, u.2.1.trans t.2.1.le, t.2.2.le.trans v.2.2⟩ (lt_of_le_of_lt u.2.1 t.2.1)

@[simp]
private lemma coord_iIooToLower_coe {u v : Set.Icc (0 : ℝ) 1} (t : Set.Ioo (u : ℝ) (v : ℝ)) :
    ((iIooToLower t).coord : ℝ) = (t : ℝ) := rfl

@[simp]
private lemma side_iIooToLower {u v : Set.Icc (0 : ℝ) 1} (t : Set.Ioo (u : ℝ) (v : ℝ)) :
    (iIooToLower t).side = false := rfl

private lemma exists_baire_index_of_continuous
    {h : DoubleArrow → DoubleArrow} (hcont : Continuous h)
    {u v : Set.Icc (0 : ℝ) 1} (t : Set.Ioo (u : ℝ) (v : ℝ)) :
    ∃ idx : Bool × ℕ,
      ∀ s : Set.Ioo (u : ℝ) (v : ℝ),
        (s : ℝ) < (t : ℝ) → (t : ℝ) - (s : ℝ) < 1 / ((idx.2 : ℝ) + 1) →
          if idx.1 then h (iIooToLower t) ≤ h (iIooToLower s)
          else h (iIooToLower s) ≤ h (iIooToLower t) := by
  set y : DoubleArrow := h (iIooToLower t)
  cases hys : y.side
  · have hy0 : (0 : ℝ) < (y.coord : ℝ) := coord_pos_of_side_eq_false y hys
    have hV_open : IsOpen (h ⁻¹' Set.Iic y) :=
      (ext rfl hys : y = lower y.coord hy0) ▸ (isClopen_Iic_lower y.coord hy0).isOpen.preimage hcont
    obtain ⟨a, hat, _, haV⟩ :=
      (exists_clopenInterval_subset_of_side hV_open
        (show h (iIooToLower t) ≤ y from le_rfl)).2 (side_iIooToLower t)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hat)
    refine ⟨(false, N), fun s hst hdiff ↦ haV ?_⟩
    dsimp at hdiff; have has : (a : ℝ) < (s : ℝ) := by linarith [coord_iIooToLower_coe t]
    exact mem_clopenInterval_of_coord_mem_Ioo hat has hst
  · have hy1 : (y.coord : ℝ) < 1 := coord_lt_one_of_side_eq_true y hys
    have hV_open : IsOpen (h ⁻¹' Set.Ici y) :=
      (ext rfl hys : y = upper y.coord hy1) ▸ (isClopen_Ici_upper y.coord hy1).isOpen.preimage hcont
    obtain ⟨a, hat, _, haV⟩ :=
      (exists_clopenInterval_subset_of_side hV_open
        (show y ≤ h (iIooToLower t) from le_rfl)).2 (side_iIooToLower t)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hat)
    refine ⟨(true, N), fun s hst hdiff ↦ haV ?_⟩
    dsimp at hdiff; have has : (a : ℝ) < (s : ℝ) := by linarith [coord_iIooToLower_coe t]
    exact mem_clopenInterval_of_coord_mem_Ioo hat has hst

private lemma exists_subinterval_iIooToLower_mem
    (u v : Set.Icc (0 : ℝ) 1) {a₁ b₁ : Set.Icc (0 : ℝ) 1} {a₀ b₀ : ℝ}
    (ha₁ : a₀ < (a₁ : ℝ)) (hab₁ : (a₁ : ℝ) < (b₁ : ℝ)) (hb₁ : (b₁ : ℝ) < b₀)
    {x : DoubleArrow} (hx : x ∈ clopenInterval a₁ b₁ hab₁)
    {Ux : Set DoubleArrow} (hUx : IsOpen Ux) (hxUx : x ∈ Ux) :
    (x.side = false →
      ∃ l : ℝ, a₀ ≤ l ∧ l < (x.coord : ℝ) ∧ (x.coord : ℝ) ≤ (b₁ : ℝ) ∧
        ∀ s : Set.Ioo (u : ℝ) (v : ℝ), l < (s : ℝ) → (s : ℝ) < (x.coord : ℝ) →
          iIooToLower s ∈ Ux) ∧
    (x.side = true →
      ∃ r : ℝ, (a₁ : ℝ) ≤ (x.coord : ℝ) ∧ (x.coord : ℝ) < r ∧ r ≤ b₀ ∧
        ∀ s : Set.Ioo (u : ℝ) (v : ℝ), (x.coord : ℝ) < (s : ℝ) → (s : ℝ) < r →
          iIooToLower s ∈ Ux) := by
  have hx_coord := coord_mem_Icc_of_mem_clopenInterval hx
  refine ⟨fun hfalse ↦ ?_, fun htrue ↦ ?_⟩
  · have ha₁_lt : (a₁ : ℝ) < (x.coord : ℝ) :=
      ((upper_le_iff _).mp hx.1).elim id fun ⟨_, hs⟩ ↦
        (Bool.false_ne_true (hfalse.symm.trans hs)).elim
    obtain ⟨a, hax, _, haUx⟩ := (exists_clopenInterval_subset_of_side hUx hxUx).2 hfalse
    refine ⟨max a₀ (a : ℝ), le_max_left _ _, max_lt (ha₁.trans ha₁_lt) hax, hx_coord.2,
      fun s hsl hsx ↦ haUx (mem_clopenInterval_of_coord_mem_Ioo hax
        ((le_max_right _ _).trans_lt hsl) hsx)⟩
  · have hlt_b₁ : (x.coord : ℝ) < (b₁ : ℝ) :=
      ((le_lower_iff _).mp hx.2).elim id fun ⟨_, hs⟩ ↦
        (Bool.false_ne_true (hs.symm.trans htrue)).elim
    obtain ⟨b, hxb, _, hbUx⟩ := (exists_clopenInterval_subset_of_side hUx hxUx).1 htrue
    refine ⟨min b₀ (b : ℝ), hx_coord.1, lt_min (hlt_b₁.trans hb₁) hxb, min_le_left _ _,
      fun s hsx hsr ↦ hbUx (mem_clopenInterval_of_coord_mem_Ioo hxb hsx
        (hsr.trans_le (min_le_right _ _)))⟩

private lemma exists_separated_subintervals_iIooToLower_mem
    (u v : Set.Icc (0 : ℝ) 1) {a₁ b₁ : Set.Icc (0 : ℝ) 1} {a₀ b₀ : ℝ}
    (ha₁ : a₀ < (a₁ : ℝ)) (hab₁ : (a₁ : ℝ) < (b₁ : ℝ)) (hb₁ : (b₁ : ℝ) < b₀)
    {x y : DoubleArrow} (hx : x ∈ clopenInterval a₁ b₁ hab₁)
    (hy : y ∈ clopenInterval a₁ b₁ hab₁) (hxy : x < y)
    {Ux Uy : Set DoubleArrow} (hUx : IsOpen Ux) (hxUx : x ∈ Ux)
    (hUy : IsOpen Uy) (hyUy : y ∈ Uy) :
    ∃ (lx rx ly ry : ℝ),
      a₀ ≤ lx ∧ lx < rx ∧ rx ≤ ly ∧ ly < ry ∧ ry ≤ b₀ ∧
      (∀ s : Set.Ioo (u : ℝ) (v : ℝ), lx < (s : ℝ) → (s : ℝ) < rx → iIooToLower s ∈ Ux) ∧
      (∀ t : Set.Ioo (u : ℝ) (v : ℝ), ly < (t : ℝ) → (t : ℝ) < ry → iIooToLower t ∈ Uy) := by
  have hx_approx := exists_subinterval_iIooToLower_mem u v ha₁ hab₁ hb₁ hx hUx hxUx
  have hy_approx := exists_subinterval_iIooToLower_mem u v ha₁ hab₁ hb₁ hy hUy hyUy
  rcases lt_iff.mp hxy with hlt | ⟨hcoord, hside⟩
  · have hlt' : (x.coord : ℝ) < (y.coord : ℝ) := hlt
    set mid : ℝ := ((x.coord : ℝ) + (y.coord : ℝ)) / 2
    have hx_mid : (x.coord : ℝ) < mid := by dsimp [mid]; linarith
    have hmid_y : mid < (y.coord : ℝ) := by dsimp [mid]; linarith
    have hx_int : ∃ lx rx : ℝ, a₀ ≤ lx ∧ lx < rx ∧ rx ≤ mid ∧
        ∀ s : Set.Ioo (u : ℝ) (v : ℝ), lx < (s : ℝ) → (s : ℝ) < rx → iIooToLower s ∈ Ux := by
      cases hxs : x.side
      · obtain ⟨l, hl0, hlx, -, hmem⟩ := hx_approx.1 hxs
        exact ⟨l, (x.coord : ℝ), hl0, hlx, hx_mid.le, hmem⟩
      · obtain ⟨r, -, hxr, -, hmem⟩ := hx_approx.2 hxs
        exact ⟨(x.coord : ℝ), min r mid,
          ha₁.le.trans (Subtype.coe_le_coe.mpr (coord_mem_Icc_of_mem_clopenInterval hx).1),
          lt_min hxr hx_mid, min_le_right _ _,
          fun s hs1 hs2 ↦ hmem s hs1 (hs2.trans_le (min_le_left _ _))⟩
    have hy_int : ∃ ly ry : ℝ, mid ≤ ly ∧ ly < ry ∧ ry ≤ b₀ ∧
        ∀ t : Set.Ioo (u : ℝ) (v : ℝ), ly < (t : ℝ) → (t : ℝ) < ry → iIooToLower t ∈ Uy := by
      cases hys : y.side
      · obtain ⟨l, -, hly, -, hmem⟩ := hy_approx.1 hys
        exact ⟨max l mid, (y.coord : ℝ), le_max_right _ _, max_lt hly hmid_y,
          (Subtype.coe_le_coe.mpr (coord_mem_Icc_of_mem_clopenInterval hy).2).trans hb₁.le,
          fun t ht1 ht2 ↦ hmem t ((le_max_left _ _).trans_lt ht1) ht2⟩
      · obtain ⟨r, -, hyr, hrb₀, hmem⟩ := hy_approx.2 hys
        exact ⟨(y.coord : ℝ), r, hmid_y.le, hyr, hrb₀, hmem⟩
    obtain ⟨lx, rx, hlx0, hlrx, hrx_mid, hx_mem⟩ := hx_int
    obtain ⟨ly, ry, hmid_ly, hlry, hry0, hy_mem⟩ := hy_int
    exact ⟨lx, rx, ly, ry, hlx0, hlrx, hrx_mid.trans hmid_ly, hlry, hry0, hx_mem, hy_mem⟩
  · have hxs : x.side = false := by revert hside; cases x.side <;> cases y.side <;> decide
    have hys : y.side = true := by revert hside; cases x.side <;> cases y.side <;> decide
    obtain ⟨lx, hlx0, hlx, -, hx_mem⟩ := hx_approx.1 hxs
    obtain ⟨ry, -, hyr, hry0, hy_mem⟩ := hy_approx.2 hys
    exact ⟨lx, (x.coord : ℝ), (y.coord : ℝ), ry, hlx0, hlx, (congrArg Subtype.val hcoord).le,
      hyr, hry0, hx_mem, hy_mem⟩

/-- Every continuous function $h \colon \mathbb{A} \to \mathbb{A}$ on a basic clopen interval
$I = [\langle u, 1 \rangle, \langle v, 0 \rangle]$ is monotone (either non-decreasing or
non-increasing) on some basic clopen subinterval $J_1 \subseteq I$. -/
theorem exists_clopenInterval_monotoneOn_or_antitoneOn
    {h : DoubleArrow → DoubleArrow} (hcont : Continuous h)
    {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ)) :
    ∃ (a₁ b₁ : Set.Icc (0 : ℝ) 1) (hab₁ : (a₁ : ℝ) < (b₁ : ℝ)),
      u ≤ a₁ ∧ b₁ ≤ v ∧
      (MonotoneOn h (clopenInterval a₁ b₁ hab₁) ∨ AntitoneOn h (clopenInterval a₁ b₁ hab₁)) := by
  let E : Bool × ℕ → Set (Set.Ioo (u : ℝ) (v : ℝ)) := fun idx ↦
    {t : Set.Ioo (u : ℝ) (v : ℝ) |
      ∀ s : Set.Ioo (u : ℝ) (v : ℝ),
        (s : ℝ) < (t : ℝ) → (t : ℝ) - (s : ℝ) < 1 / ((idx.2 : ℝ) + 1) →
          if idx.1 then h (iIooToLower t) ≤ h (iIooToLower s)
          else h (iIooToLower s) ≤ h (iIooToLower t)}
  have : BaireSpace (Set.Ioo (u : ℝ) (v : ℝ)) := isOpen_Ioo.baireSpace
  have : Nonempty (Set.Ioo (u : ℝ) (v : ℝ)) :=
    ⟨⟨((u : ℝ) + (v : ℝ)) / 2, by linarith, by linarith⟩⟩
  have hcov : (⋃ idx : Bool × ℕ, closure (E idx)) = Set.univ :=
    eq_univ_of_forall fun t ↦
      let ⟨idx, hidx⟩ := exists_baire_index_of_continuous hcont t
      mem_iUnion.mpr ⟨idx, subset_closure hidx⟩
  obtain ⟨⟨σ, N⟩, x₀, hx₀⟩ :=
    nonempty_interior_of_iUnion_of_closed (fun idx ↦ isClosed_closure) hcov
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := closure (E (σ, N))))
  have hx₀W : (x₀ : ℝ) ∈ W := by change x₀ ∈ Subtype.val ⁻¹' W; rwa [hW_eq]
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hW_open (x₀ : ℝ) hx₀W
  let δ : ℝ := min (min (ε / 2) (1 / (3 * ((N : ℝ) + 1))))
    (min (((x₀ : ℝ) - (u : ℝ)) / 2) (((v : ℝ) - (x₀ : ℝ)) / 2))
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hε_pos) (by positivity))
    (lt_min (by linarith [x₀.2.1]) (by linarith [x₀.2.2]))
  have hδ_ε : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_N : δ ≤ 1 / (3 * ((N : ℝ) + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_u : δ ≤ ((x₀ : ℝ) - (u : ℝ)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_v : δ ≤ ((v : ℝ) - (x₀ : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set a₀ : ℝ := (x₀ : ℝ) - δ
  set b₀ : ℝ := (x₀ : ℝ) + δ
  have ha₀ : (u : ℝ) < a₀ := by dsimp [a₀]; linarith [x₀.2.1]
  have hb₀ : b₀ < (v : ℝ) := by dsimp [b₀]; linarith [x₀.2.2]
  let a₁ : Set.Icc (0 : ℝ) 1 :=
    ⟨(x₀ : ℝ) - δ / 2, by linarith [u.2.1, ha₀], by linarith [v.2.2, hb₀]⟩
  let b₁ : Set.Icc (0 : ℝ) 1 :=
    ⟨(x₀ : ℝ) + δ / 2, by linarith [u.2.1, ha₀], by linarith [v.2.2, hb₀]⟩
  have ha₁ : a₀ < (a₁ : ℝ) := by change (x₀ : ℝ) - δ < (x₀ : ℝ) - δ / 2; linarith
  have hab₁ : (a₁ : ℝ) < (b₁ : ℝ) := by change (x₀ : ℝ) - δ / 2 < (x₀ : ℝ) + δ / 2; linarith
  have hb₁ : (b₁ : ℝ) < b₀ := by change (x₀ : ℝ) + δ / 2 < (x₀ : ℝ) + δ; linarith
  have hlen : b₀ - a₀ < 1 / ((N : ℝ) + 1) := by
    have h1 : 1 / (3 * ((N : ℝ) + 1)) * 2 < 1 / ((N : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    dsimp [a₀, b₀]; linarith
  have hdense : ∀ c d : ℝ, a₀ ≤ c → c < d → d ≤ b₀ →
      ∃ t ∈ E (σ, N), c < (t : ℝ) ∧ (t : ℝ) < d := fun c d hac hcd hdb ↦ by
    let m : Set.Ioo (u : ℝ) (v : ℝ) := ⟨(c + d) / 2, by linarith, by linarith⟩
    have hm_ball : (m : ℝ) ∈ Metric.ball (x₀ : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      change -ε < (c + d) / 2 - (x₀ : ℝ) ∧ (c + d) / 2 - (x₀ : ℝ) < ε; constructor <;> linarith
    have hm_cl : m ∈ closure (E (σ, N)) := interior_subset (hW_eq ▸ hball hm_ball)
    obtain ⟨t, ht_cd, htE⟩ := mem_closure_iff.mp hm_cl _
      (isOpen_Ioo.preimage continuous_subtype_val)
      (show c < (c + d) / 2 ∧ (c + d) / 2 < d by constructor <;> linarith)
    exact ⟨t, htE, ht_cd.1, ht_cd.2⟩
  have hrel : ∀ x ∈ clopenInterval a₁ b₁ hab₁, ∀ y ∈ clopenInterval a₁ b₁ hab₁,
      x ≤ y → if σ then h y ≤ h x else h x ≤ h y := fun x hx y hy hxy ↦ by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · split_ifs <;> exact le_rfl
    · by_contra hnot
      have hopen_compl : IsOpen {q : DoubleArrow × DoubleArrow |
          ¬ (if σ then h q.2 ≤ h q.1 else h q.1 ≤ h q.2)} := by
        cases σ
        · exact (isClosed_le (hcont.comp continuous_fst) (hcont.comp continuous_snd)).isOpen_compl
        · exact (isClosed_le (hcont.comp continuous_snd) (hcont.comp continuous_fst)).isOpen_compl
      obtain ⟨Ux, Uy, hUx, hUy, hxUx, hyUy, hprod⟩ :=
        isOpen_prod_iff.mp hopen_compl x y hnot
      obtain ⟨lx, rx, ly, ry, hlx0, hlrx, hrxly, hlry, hry0, hx_mem, hy_mem⟩ :=
        exists_separated_subintervals_iIooToLower_mem u v ha₁ hab₁ hb₁ hx hy hlt
          hUx hxUx hUy hyUy
      let s : Set.Ioo (u : ℝ) (v : ℝ) := ⟨(lx + rx) / 2, by linarith, by linarith⟩
      have hsUx : iIooToLower s ∈ Ux :=
        hx_mem s (by change lx < (lx + rx) / 2; linarith) (by change (lx + rx) / 2 < rx; linarith)
      obtain ⟨t, htE, hlyt, htry⟩ := hdense ly ry (hlx0.trans (hlrx.le.trans hrxly)) hlry hry0
      exact hprod (mk_mem_prod hsUx (hy_mem t hlyt htry))
        (htE s (by change (lx + rx) / 2 < (t : ℝ); linarith)
          (by change (t : ℝ) - (lx + rx) / 2 < 1 / ((N : ℝ) + 1); linarith))
  refine ⟨a₁, b₁, hab₁, Subtype.coe_le_coe.mp (ha₀.trans ha₁).le,
    Subtype.coe_le_coe.mp (hb₁.trans hb₀).le, ?_⟩
  cases σ <;> [exact Or.inl hrel; exact Or.inr hrel]

/-- **Full Proposition 4.5 (`[BM23, Proposition 2.2]`)** (Section 4, pp. 5–6):
For any continuous function $h \colon \mathbb{A} \to \mathbb{A}$ and any basic clopen interval
$I = [\langle u, 1 \rangle, \langle v, 0 \rangle] \subseteq \mathbb{A}$ ($u < v$), there exists a
basic clopen subinterval $J \subseteq I$ such that either $h \restriction J$ is constant or
$h \restriction J$ is strictly monotone. -/
theorem exists_clopenInterval_const_or_strictMonoOn
    {h : DoubleArrow → DoubleArrow} (hcont : Continuous h)
    {u v : Set.Icc (0 : ℝ) 1} (huv : (u : ℝ) < (v : ℝ)) :
    ∃ (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)),
      u ≤ a ∧ b ≤ v ∧
      ((∀ x ∈ clopenInterval a b hab, ∀ y ∈ clopenInterval a b hab, h x = h y) ∨
       StrictMonoOn h (clopenInterval a b hab) ∨
       StrictAntiOn h (clopenInterval a b hab)) := by
  obtain ⟨a₁, b₁, hab₁, hua₁, hb₁v, hmono⟩ :=
    exists_clopenInterval_monotoneOn_or_antitoneOn hcont huv
  rcases hmono with hm | ha
  · obtain ⟨a, b, hab, ha₁a, hbb₁, hres⟩ :=
      exists_clopenInterval_const_or_strictMonoOn_of_monotoneOn hcont hab₁ hm
    exact ⟨a, b, hab, hua₁.trans ha₁a, hbb₁.trans hb₁v, hres.imp_right Or.inl⟩
  · obtain ⟨a, b, hab, ha₁a, hbb₁, hres⟩ :=
      exists_clopenInterval_const_or_strictAntiOn_of_antitoneOn hcont hab₁ ha
    exact ⟨a, b, hab, hua₁.trans ha₁a, hbb₁.trans hb₁v, hres.imp_right Or.inr⟩

/-! ### 3. Proposition 4.6 (`\label{clopensubsets}`): Clopen Subsets of $\mathbb{A}^m$ -/

theorem lower_lt_upper_of_le {a b : Set.Icc (0 : ℝ) 1}
    (ha : (0 : ℝ) < (a : ℝ)) (hb : (b : ℝ) < 1) (hab : a ≤ b) :
    lower a ha < upper b hb :=
  lt_iff.mpr ((lt_or_eq_of_le hab).imp_right fun h ↦ ⟨h, Bool.false_lt_true⟩)

theorem disjoint_clopenInterval_of_le {a₁ b₁ a₂ b₂ : Set.Icc (0 : ℝ) 1}
    (h₁ : (a₁ : ℝ) < (b₁ : ℝ)) (h₂ : (a₂ : ℝ) < (b₂ : ℝ)) (hle : b₁ ≤ a₂) :
    Disjoint (clopenInterval a₁ b₁ h₁) (clopenInterval a₂ b₂ h₂) :=
  Set.disjoint_iff.mpr fun p ⟨hp₁, hp₂⟩ ↦
    lt_irrefl p ((hp₁.2.trans_lt (lower_lt_upper_of_le _ _ hle)).trans_le hp₂.1)

theorem clopenInterval_union_clopenInterval {a c b : Set.Icc (0 : ℝ) 1}
    (hac : (a : ℝ) < (c : ℝ)) (hcb : (c : ℝ) < (b : ℝ)) :
    clopenInterval a c hac ∪ clopenInterval c b hcb = clopenInterval a b (hac.trans hcb) := by
  ext p; simp only [clopenInterval_def, mem_union, mem_Icc]
  have hcl : lower c (lt_of_le_of_lt a.2.1 hac) < upper c (lt_of_lt_of_le hcb b.2.2) :=
    lower_lt_upper c (lt_of_le_of_lt a.2.1 hac) (lt_of_lt_of_le hcb b.2.2)
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans (hcl.le.trans (upper_le_lower_of_lt hcb))⟩
    · exact ⟨(upper_le_lower_of_lt hac).trans (hcl.le.trans h1), h2⟩
  · by_cases hpc : p ≤ lower c (lt_of_le_of_lt a.2.1 hac)
    · exact Or.inl ⟨h1, hpc⟩
    · refine Or.inr ⟨?_, h2⟩
      change p ∈ Set.Ici (upper c (lt_of_lt_of_le hcb b.2.2))
      rw [Ici_upper_eq_Ioi_lower c (lt_of_le_of_lt a.2.1 hac) (lt_of_lt_of_le hcb b.2.2)]
      exact not_le.mp hpc

private structure ClopenBox (m : ℕ) where
  a : Fin m → Set.Icc (0 : ℝ) 1
  b : Fin m → Set.Icc (0 : ℝ) 1
  lt : ∀ i : Fin m, (a i : ℝ) < (b i : ℝ)

private def ClopenBox.toSet {m : ℕ} (B : ClopenBox m) : Set (Fin m → DoubleArrow) :=
  Set.pi Set.univ fun i ↦ clopenInterval (B.a i) (B.b i) (B.lt i)

private def ClopenBox.rep {m : ℕ} (B : ClopenBox m) : Fin m → DoubleArrow :=
  fun i ↦ upper (B.a i) (lt_of_lt_of_le (B.lt i) (B.b i).2.2)

private lemma ClopenBox.rep_mem {m : ℕ} (B : ClopenBox m) : B.rep ∈ B.toSet :=
  fun i _ ↦ upper_mem_clopenInterval (B.a i) (B.b i) (B.lt i)

private lemma ClopenBox.isClopen_toSet {m : ℕ} (B : ClopenBox m) : IsClopen B.toSet :=
  ⟨isClosed_set_pi fun i _ ↦ isClosed_clopenInterval (B.a i) (B.b i) (B.lt i),
   isOpen_set_pi finite_univ fun i _ ↦ isOpen_clopenInterval (B.a i) (B.b i) (B.lt i)⟩

private def ClopenBox.univ (m : ℕ) : ClopenBox m := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

@[simp]
private lemma ClopenBox.toSet_univ (m : ℕ) : (ClopenBox.univ m).toSet = Set.univ := by
  ext x; simp [ClopenBox.toSet, ClopenBox.univ]

private def ClopenBox.homeomorphPi {m : ℕ} (B : ClopenBox m) :
    B.toSet ≃ₜ (Fin m → DoubleArrow) :=
  let e1 : B.toSet ≃ₜ (∀ i : Fin m, clopenInterval (B.a i) (B.b i) (B.lt i)) :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i trivial⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).1, fun i _ ↦ (y i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        continuous_pi fun i ↦ ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).subtype_mk _ }
  e1.trans (Homeomorph.piCongrRight fun i ↦ clopenIntervalHomeomorph (B.a i) (B.b i) (B.lt i))

private def ClopenBox.leftPiece {m : ℕ} (A : ClopenBox m) (i : Fin m) (c : Set.Icc (0 : ℝ) 1)
    (hac : (A.a i : ℝ) < (c : ℝ)) : ClopenBox m where
  a := A.a
  b := Function.update A.b i c
  lt j := by by_cases hj : j = i <;> [subst hj; skip] <;> simp [*, A.lt]

private def ClopenBox.rightPiece {m : ℕ} (A : ClopenBox m) (i : Fin m) (c : Set.Icc (0 : ℝ) 1)
    (hcb : (c : ℝ) < (A.b i : ℝ)) : ClopenBox m where
  a := Function.update A.a i c
  b := A.b
  lt j := by by_cases hj : j = i <;> [subst hj; skip] <;> simp [*, A.lt]

private lemma ClopenBox.leftPiece_union_rightPiece {m : ℕ} (A : ClopenBox m) (i : Fin m)
    (c : Set.Icc (0 : ℝ) 1) (hac : (A.a i : ℝ) < (c : ℝ)) (hcb : (c : ℝ) < (A.b i : ℝ)) :
    (A.leftPiece i c hac).toSet ∪ (A.rightPiece i c hcb).toSet = A.toSet := by
  ext x; simp only [ClopenBox.toSet, mem_union, mem_univ_pi]
  constructor
  · rintro (h | h) j <;> by_cases hj : j = i
    · subst hj; rw [← clopenInterval_union_clopenInterval hac hcb]
      exact Or.inl (by simpa [ClopenBox.leftPiece] using h j)
    · simpa [ClopenBox.leftPiece, hj] using h j
    · subst hj; rw [← clopenInterval_union_clopenInterval hac hcb]
      exact Or.inr (by simpa [ClopenBox.rightPiece] using h j)
    · simpa [ClopenBox.rightPiece, hj] using h j
  · intro h
    have hi : x i ∈ clopenInterval (A.a i) c hac ∪ clopenInterval c (A.b i) hcb := by
      rw [clopenInterval_union_clopenInterval hac hcb]; exact h i
    rcases hi with hleft | hright
    · left; intro j; by_cases hj : j = i
      · subst hj; simpa [ClopenBox.leftPiece] using hleft
      · simpa [ClopenBox.leftPiece, hj] using h j
    · right; intro j; by_cases hj : j = i
      · subst hj; simpa [ClopenBox.rightPiece] using hright
      · simpa [ClopenBox.rightPiece, hj] using h j

private lemma ClopenBox.disjoint_leftPiece_rightPiece {m : ℕ} (A : ClopenBox m) (i : Fin m)
    (c : Set.Icc (0 : ℝ) 1) (hac : (A.a i : ℝ) < (c : ℝ)) (hcb : (c : ℝ) < (A.b i : ℝ)) :
    Disjoint (A.leftPiece i c hac).toSet (A.rightPiece i c hcb).toSet := by
  rw [Set.disjoint_iff]; rintro x ⟨h1, h2⟩
  have hx1 : x i ∈ clopenInterval (A.a i) c hac := by
    simpa [ClopenBox.toSet, ClopenBox.leftPiece] using h1 i trivial
  have hx2 : x i ∈ clopenInterval c (A.b i) hcb := by
    simpa [ClopenBox.toSet, ClopenBox.rightPiece] using h2 i trivial
  exact Set.disjoint_iff.mp (disjoint_clopenInterval_of_le hac hcb le_rfl) ⟨hx1, hx2⟩

private def ClopenBox.cutAt {m : ℕ} (i : Fin m) (c : Set.Icc (0 : ℝ) 1)
    (A : ClopenBox m) : List (ClopenBox m) :=
  if hac : (A.a i : ℝ) < (c : ℝ) then
    if hcb : (c : ℝ) < (A.b i : ℝ) then [A.leftPiece i c hac, A.rightPiece i c hcb] else [A]
  else [A]

private lemma ClopenBox.biUnion_cutAt {m : ℕ} (i : Fin m) (c : Set.Icc (0 : ℝ) 1)
    (A : ClopenBox m) : (⋃ B ∈ ClopenBox.cutAt i c A, B.toSet) = A.toSet := by
  dsimp [ClopenBox.cutAt]; split_ifs with hac hcb <;> simp [ClopenBox.leftPiece_union_rightPiece]

private lemma ClopenBox.subset_of_mem_cutAt {m : ℕ} {i : Fin m} {c : Set.Icc (0 : ℝ) 1}
    {A B : ClopenBox m} (hB : B ∈ ClopenBox.cutAt i c A) : B.toSet ⊆ A.toSet :=
  fun _ hx ↦ ClopenBox.biUnion_cutAt i c A ▸ mem_iUnion₂.mpr ⟨B, hB, hx⟩

private lemma ClopenBox.bounds_of_mem_cutAt {m : ℕ} {i : Fin m} {c : Set.Icc (0 : ℝ) 1}
    {A B : ClopenBox m} (hB : B ∈ ClopenBox.cutAt i c A) (j : Fin m) :
    A.a j ≤ B.a j ∧ B.b j ≤ A.b j := by
  dsimp [ClopenBox.cutAt] at hB; split_ifs at hB with hac hcb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · refine ⟨le_rfl, ?_⟩; by_cases hj : j = i <;> [subst hj; skip] <;>
        simp [ClopenBox.leftPiece, *, Subtype.coe_le_coe.mp hcb.le]
    · refine ⟨?_, le_rfl⟩; by_cases hj : j = i <;> [subst hj; skip] <;>
        simp [ClopenBox.rightPiece, *, Subtype.coe_le_coe.mp hac.le]
  · simp only [List.mem_singleton] at hB; subst hB; exact ⟨le_rfl, le_rfl⟩
  · simp only [List.mem_singleton] at hB; subst hB; exact ⟨le_rfl, le_rfl⟩

private lemma ClopenBox.sep_of_mem_cutAt {m : ℕ} {i : Fin m} {c : Set.Icc (0 : ℝ) 1}
    {A B : ClopenBox m} (hB : B ∈ ClopenBox.cutAt i c A) : B.b i ≤ c ∨ c ≤ B.a i := by
  dsimp [ClopenBox.cutAt] at hB; split_ifs at hB with hac hcb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl <;>
      [exact Or.inl (by simp [ClopenBox.leftPiece]); exact Or.inr (by simp [ClopenBox.rightPiece])]
  · simp only [List.mem_singleton] at hB; subst hB
    exact Or.inl (Subtype.coe_le_coe.mp (not_lt.mp hcb))
  · simp only [List.mem_singleton] at hB; subst hB
    exact Or.inr (Subtype.coe_le_coe.mp (not_lt.mp hac))

private lemma ClopenBox.pairwise_cutAt {m : ℕ} (i : Fin m) (c : Set.Icc (0 : ℝ) 1)
    (A : ClopenBox m) :
    (ClopenBox.cutAt i c A).Pairwise (fun X Y ↦ Disjoint X.toSet Y.toSet) := by
  dsimp [ClopenBox.cutAt]; split_ifs with hac hcb <;> simp [ClopenBox.disjoint_leftPiece_rightPiece]

private def refineGrid {m : ℕ} :
    List (Fin m × Set.Icc (0 : ℝ) 1) → List (ClopenBox m)
  | [] => [ClopenBox.univ m]
  | (i, c) :: rest => (refineGrid rest).flatMap (ClopenBox.cutAt i c)

private lemma biUnion_refineGrid {m : ℕ} (cuts : List (Fin m × Set.Icc (0 : ℝ) 1)) :
    (⋃ G ∈ refineGrid cuts, G.toSet) = Set.univ := by
  induction cuts with
  | nil => simp [refineGrid]
  | cons p rest ih =>
    rcases p with ⟨i, c⟩; ext x
    simp only [refineGrid, List.mem_flatMap, mem_iUnion, exists_prop, mem_univ, iff_true]
    have hx : x ∈ ⋃ G₀ ∈ refineGrid rest, G₀.toSet := by rw [ih]; trivial
    obtain ⟨G₀, hG₀, hxG₀⟩ := by simpa only [mem_iUnion, exists_prop] using hx
    rw [← ClopenBox.biUnion_cutAt i c G₀] at hxG₀
    obtain ⟨G, hG, hxG⟩ := by simpa only [mem_iUnion, exists_prop] using hxG₀
    exact ⟨G, ⟨G₀, hG₀, hG⟩, hxG⟩

private lemma pairwise_refineGrid {m : ℕ} (cuts : List (Fin m × Set.Icc (0 : ℝ) 1)) :
    (refineGrid cuts).Pairwise (fun X Y ↦ Disjoint X.toSet Y.toSet) := by
  induction cuts with
  | nil => simp [refineGrid]
  | cons p rest ih =>
    rcases p with ⟨i, c⟩; rw [refineGrid, List.pairwise_flatMap]
    refine ⟨fun G₀ _ ↦ ClopenBox.pairwise_cutAt i c G₀, ih.imp ?_⟩
    intro G₁ G₂ hdisj X hX Y hY
    exact hdisj.mono (ClopenBox.subset_of_mem_cutAt hX) (ClopenBox.subset_of_mem_cutAt hY)

private lemma sep_of_mem_refineGrid {m : ℕ} (cuts : List (Fin m × Set.Icc (0 : ℝ) 1))
    {i : Fin m} {c : Set.Icc (0 : ℝ) 1} (hmem : (i, c) ∈ cuts)
    {G : ClopenBox m} (hG : G ∈ refineGrid cuts) :
    G.b i ≤ c ∨ c ≤ G.a i := by
  induction cuts generalizing G with
  | nil => nomatch hmem
  | cons p rest ih =>
    rcases p with ⟨j, d⟩; obtain ⟨G₀, hG₀, hGG₀⟩ := List.mem_flatMap.mp hG
    simp only [List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hrest
    · exact ClopenBox.sep_of_mem_cutAt hGG₀
    · have hbounds := ClopenBox.bounds_of_mem_cutAt hGG₀ i
      exact (ih hrest hG₀).imp (hbounds.2.trans ·) (·.trans hbounds.1)

private def boxCuts {m : ℕ} (B : ClopenBox m) : List (Fin m × Set.Icc (0 : ℝ) 1) :=
  (List.finRange m).flatMap fun i ↦ [(i, B.a i), (i, B.b i)]

private lemma mem_boxCuts_a {m : ℕ} (B : ClopenBox m) (i : Fin m) : (i, B.a i) ∈ boxCuts B :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩

private lemma mem_boxCuts_b {m : ℕ} (B : ClopenBox m) (i : Fin m) : (i, B.b i) ∈ boxCuts B :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp⟩

private lemma subset_of_inter_nonempty_of_boxCuts_subset {m : ℕ}
    {cuts : List (Fin m × Set.Icc (0 : ℝ) 1)} {B G : ClopenBox m}
    (hsub : ∀ p ∈ boxCuts B, p ∈ cuts) (hG : G ∈ refineGrid cuts)
    (hne : (G.toSet ∩ B.toSet).Nonempty) : G.toSet ⊆ B.toSet := by
  obtain ⟨x, hxG, hxB⟩ := hne; intro y hy i _
  have hxi : x i ∈ clopenInterval (G.a i) (G.b i) (G.lt i) ∩
      clopenInterval (B.a i) (B.b i) (B.lt i) := ⟨hxG i trivial, hxB i trivial⟩
  have ha : B.a i ≤ G.a i :=
    (sep_of_mem_refineGrid cuts (hsub _ (mem_boxCuts_a B i)) hG).elim
      (fun hle ↦ (Set.disjoint_iff.mp
        (disjoint_clopenInterval_of_le (G.lt i) (B.lt i) hle) hxi).elim) id
  have hb : G.b i ≤ B.b i :=
    (sep_of_mem_refineGrid cuts (hsub _ (mem_boxCuts_b B i)) hG).elim id
      (fun hge ↦ (Set.disjoint_iff.mp
        (disjoint_clopenInterval_of_le (B.lt i) (G.lt i) hge) ⟨hxi.2, hxi.1⟩).elim)
  exact clopenInterval_subset_clopenInterval (B.lt i) (G.lt i) ha hb (hy i trivial)

private lemma exists_clopenBox_subset {m : ℕ} {U : Set (Fin m → DoubleArrow)} (hU : IsOpen U)
    {x : Fin m → DoubleArrow} (hx : x ∈ U) :
    ∃ B : ClopenBox m, x ∈ B.toSet ∧ B.toSet ⊆ U := by
  obtain ⟨I, V, hV, hVU⟩ := isOpen_pi_iff.mp hU x hx
  have hex : ∀ i : Fin m, ∃ (a b : Set.Icc (0 : ℝ) 1) (hab : (a : ℝ) < (b : ℝ)),
      x i ∈ clopenInterval a b hab ∧ (i ∈ I → clopenInterval a b hab ⊆ V i) := fun i ↦ by
    by_cases hi : i ∈ I
    · obtain ⟨a, b, hab, hxi, hsub⟩ := exists_clopenInterval_subset (hV i hi).1 (hV i hi).2
      exact ⟨a, b, hab, hxi, fun _ ↦ hsub⟩
    · exact ⟨0, 1, zero_lt_one, by simp, fun h ↦ (hi h).elim⟩
  choose a b hab hmem hsub using hex
  exact ⟨⟨a, b, hab⟩, fun i _ ↦ hmem i, fun y hy ↦ hVU fun i hi ↦ hsub i hi (hy i trivial)⟩

private lemma exists_disjoint_clopenBox_list_of_isClopen {m : ℕ}
    {U : Set (Fin m → DoubleArrow)} (hU : IsClopen U) :
    ∃ L : List (ClopenBox m),
      L.Pairwise (fun X Y ↦ Disjoint X.toSet Y.toSet) ∧ (⋃ B ∈ L, B.toSet) = U := by
  classical
  choose B hB_mem hB_sub using fun x : U ↦ exists_clopenBox_subset hU.isOpen x.2
  have hcov : U ⊆ ⋃ x : U, (B x).toSet :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hB_mem ⟨x, hx⟩⟩
  obtain ⟨s, hs_cov⟩ := hU.isClosed.isCompact.elim_finite_subcover
    (fun x : U ↦ (B x).toSet) (fun x ↦ (B x).isClopen_toSet.isOpen) hcov
  have hU_eq : (⋃ x ∈ s, (B x).toSet) = U :=
    Subset.antisymm (iUnion₂_subset fun x _ ↦ hB_sub x) hs_cov
  let boxes : List (ClopenBox m) := s.toList.map B
  have hboxes_eq : (⋃ X ∈ boxes, X.toSet) = U := by rw [← hU_eq]; ext y; simp [boxes]
  let cuts : List (Fin m × Set.Icc (0 : ℝ) 1) := boxes.flatMap boxCuts
  let L : List (ClopenBox m) := (refineGrid cuts).filter (fun G ↦ decide (G.rep ∈ U))
  refine ⟨L, (pairwise_refineGrid cuts).filter _, ?_⟩
  have hG_sub : ∀ G ∈ refineGrid cuts, (G.toSet ∩ U).Nonempty → G.toSet ⊆ U := by
    rintro G hG ⟨y, hyG, hyU⟩; rw [← hboxes_eq] at hyU
    obtain ⟨X, hX, hyX⟩ := by simpa only [mem_iUnion, exists_prop] using hyU
    exact (subset_of_inter_nonempty_of_boxCuts_subset
      (fun p hp ↦ List.mem_flatMap.mpr ⟨X, hX, hp⟩) hG ⟨y, hyG, hyX⟩).trans
      (fun z hz ↦ by rw [← hboxes_eq]; exact mem_iUnion₂.mpr ⟨X, hX, hz⟩)
  ext y; simp only [L, List.mem_filter, decide_eq_true_eq, mem_iUnion, exists_prop]
  refine ⟨fun ⟨G, ⟨hG, hrep⟩, hyG⟩ ↦ hG_sub G hG ⟨G.rep, G.rep_mem, hrep⟩ hyG, fun hyU ↦ ?_⟩
  have hy_univ : y ∈ ⋃ G ∈ refineGrid cuts, G.toSet := by rw [biUnion_refineGrid]; trivial
  obtain ⟨G, hG, hyG⟩ := by simpa only [mem_iUnion, exists_prop] using hy_univ
  exact ⟨G, ⟨hG, hG_sub G hG ⟨y, hyG, hyU⟩ G.rep_mem⟩, hyG⟩

private lemma exists_disjoint_clopenBox_list_univ {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, ∃ L : List (ClopenBox m),
      L.length = k + 1 ∧
      L.Pairwise (fun X Y ↦ Disjoint X.toSet Y.toSet) ∧
      (⋃ B ∈ L, B.toSet) = Set.univ
  | 0 => ⟨[ClopenBox.univ m], rfl, by simp, by simp⟩
  | k + 1 => by
    obtain ⟨L, hlen, hpair, hunion⟩ := exists_disjoint_clopenBox_list_univ hm k
    rcases L with _ | ⟨B, rest⟩
    · simp at hlen
    · let i₀ : Fin m := ⟨0, hm⟩
      let c : Set.Icc (0 : ℝ) 1 := ⟨((B.a i₀ : ℝ) + (B.b i₀ : ℝ)) / 2,
        by linarith [(B.a i₀).2.1, (B.b i₀).2.1], by linarith [(B.a i₀).2.2, (B.b i₀).2.2]⟩
      have hac : (B.a i₀ : ℝ) < (c : ℝ) := by
        change (B.a i₀ : ℝ) < ((B.a i₀ : ℝ) + (B.b i₀ : ℝ)) / 2; linarith [B.lt i₀]
      have hcb : (c : ℝ) < (B.b i₀ : ℝ) := by
        change ((B.a i₀ : ℝ) + (B.b i₀ : ℝ)) / 2 < (B.b i₀ : ℝ); linarith [B.lt i₀]
      let B₁ := B.leftPiece i₀ c hac
      let B₂ := B.rightPiece i₀ c hcb
      have hB_eq : B₁.toSet ∪ B₂.toSet = B.toSet := B.leftPiece_union_rightPiece i₀ c hac hcb
      have hB₁_sub : B₁.toSet ⊆ B.toSet := hB_eq ▸ subset_union_left
      have hB₂_sub : B₂.toSet ⊆ B.toSet := hB_eq ▸ subset_union_right
      rw [List.pairwise_cons] at hpair
      refine ⟨B₁ :: B₂ :: rest, by simp only [List.length_cons] at hlen ⊢; omega, ?_, ?_⟩
      · rw [List.pairwise_cons, List.pairwise_cons]
        refine ⟨fun Y hY ↦ ?_, fun Y hY ↦ (hpair.1 Y hY).mono_left hB₂_sub, hpair.2⟩
        rcases List.mem_cons.mp hY with rfl | hY
        · exact B.disjoint_leftPiece_rightPiece i₀ c hac hcb
        · exact (hpair.1 Y hY).mono_left hB₁_sub
      · rw [← hunion]
        ext x; simp only [List.mem_cons, iUnion_iUnion_eq_or_left, ← union_assoc, hB_eq]

private def homeomorphUnionOfDisjointIsClopen {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {S T : Set X} (hS : IsClopen S) (hT : IsClopen T)
    (hdisj : Disjoint S T) : (S ⊕ T) ≃ₜ ↥(S ∪ T) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS.isClosed.isCompact
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT.isClosed.isCompact
  let f : S ⊕ T → ↥(S ∪ T) :=
    Sum.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun x ↦ ⟨x.1, Or.inr x.2⟩)
  have hf_cont : Continuous f :=
    continuous_sum_dom.mpr
      ⟨continuous_subtype_val.subtype_mk _, continuous_subtype_val.subtype_mk _⟩
  have hf_bij : Bijective f := by
    refine ⟨?_, fun ⟨z, hz⟩ ↦ hz.elim (fun h ↦ ⟨Sum.inl ⟨z, h⟩, rfl⟩) fun h ↦ ⟨Sum.inr ⟨z, h⟩, rfl⟩⟩
    rintro (x | x) (y | y) h <;>
      have hval : (x : X) = (y : X) := congrArg (fun z : ↥(S ∪ T) ↦ z.1) h
    · exact congrArg Sum.inl (Subtype.ext hval)
    · exact (Set.disjoint_iff.mp hdisj ⟨x.2, hval ▸ y.2⟩).elim
    · exact (Set.disjoint_iff.mp hdisj ⟨hval ▸ y.2, x.2⟩).elim
    · exact congrArg Sum.inr (Subtype.ext hval)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont

private lemma isClopen_biUnion_clopenBox {m : ℕ} (L : List (ClopenBox m)) :
    IsClopen (⋃ B ∈ L, B.toSet) := by
  induction L with
  | nil => simp [isClopen_empty]
  | cons B rest ih =>
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left]; exact B.isClopen_toSet.union ih

private lemma nonempty_homeomorph_biUnion_of_length_eq {m : ℕ} :
    ∀ (L₁ L₂ : List (ClopenBox m)),
      L₁.length = L₂.length →
      L₁.Pairwise (fun X Y ↦ Disjoint X.toSet Y.toSet) →
      L₂.Pairwise (fun X Y ↦ Disjoint X.toSet Y.toSet) →
      Nonempty (↥(⋃ B ∈ L₁, B.toSet) ≃ₜ ↥(⋃ B ∈ L₂, B.toSet))
  | [], [], _, _, _ => ⟨Homeomorph.refl _⟩
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | B₁ :: R₁, B₂ :: R₂, hlen, hp₁, hp₂ => by
    rw [List.pairwise_cons] at hp₁ hp₂
    obtain ⟨eR⟩ := nonempty_homeomorph_biUnion_of_length_eq R₁ R₂ (Nat.succ.inj hlen) hp₁.2 hp₂.2
    let eB : B₁.toSet ≃ₜ B₂.toSet := B₁.homeomorphPi.trans B₂.homeomorphPi.symm
    let e₁ := homeomorphUnionOfDisjointIsClopen B₁.isClopen_toSet
      (isClopen_biUnion_clopenBox R₁) (Set.disjoint_iUnion₂_right.mpr hp₁.1)
    let e₂ := homeomorphUnionOfDisjointIsClopen B₂.isClopen_toSet
      (isClopen_biUnion_clopenBox R₂) (Set.disjoint_iUnion₂_right.mpr hp₂.1)
    have heq₁ : (⋃ B ∈ B₁ :: R₁, B.toSet) = B₁.toSet ∪ ⋃ B ∈ R₁, B.toSet := by simp
    have heq₂ : (⋃ B ∈ B₂ :: R₂, B.toSet) = B₂.toSet ∪ ⋃ B ∈ R₂, B.toSet := by simp
    exact ⟨(Homeomorph.setCongr heq₁).trans
      (e₁.symm.trans ((eB.sumCongr eR).trans (e₂.trans (Homeomorph.setCongr heq₂.symm))))⟩

/-- **Proposition 4.6 (`\label{clopensubsets}`)** (`[BM23, Proposition 3.2]`, Section 4, p. 5):
Every nonempty clopen subset $U \subseteq \mathbb{A}^m$ is homeomorphic to $\mathbb{A}^m$. -/
theorem nonempty_homeomorph_pi_of_isClopen {m : ℕ}
    {U : Set (Fin m → DoubleArrow)} (hU : IsClopen U) (hne : U.Nonempty) :
    Nonempty (U ≃ₜ (Fin m → DoubleArrow)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨x₀, hx₀⟩ := hne
    have hU_univ : U = Set.univ := eq_univ_of_forall fun x ↦ by convert hx₀
    rw [hU_univ]; exact ⟨Homeomorph.Set.univ (Fin 0 → DoubleArrow)⟩
  · obtain ⟨L₁, hp₁, hU₁⟩ := exists_disjoint_clopenBox_list_of_isClopen hU
    have hL₁_ne : L₁ ≠ [] := by
      rintro rfl; simp only [List.not_mem_nil, iUnion_of_empty, iUnion_empty] at hU₁
      exact hne.ne_empty hU₁.symm
    have hlen_pos : 1 ≤ L₁.length := List.length_pos_iff.mpr hL₁_ne
    obtain ⟨L₂, hlen₂, hp₂, hU₂⟩ := exists_disjoint_clopenBox_list_univ hm (L₁.length - 1)
    obtain ⟨e⟩ := nonempty_homeomorph_biUnion_of_length_eq L₁ L₂ (by omega) hp₁ hp₂
    rw [hU₁, hU₂] at e
    exact ⟨e.trans (Homeomorph.Set.univ (Fin m → DoubleArrow))⟩

end DoubleArrow

/-! ### 4. Lemma 4.7: Homogeneous $\mathcal{C}_m(\mathbb{A}) \simeq_t \mathbb{A}^{2m}$ -/

section Lemma4_7

open DoubleArrow

private def sepA (m : ℕ) (i : Fin (2 * m)) : Set.Icc (0 : ℝ) 1 :=
  ⟨(2 * (i.1 : ℝ) + 1) / (4 * (m : ℝ) + 2), by positivity, (div_le_one (by positivity)).mpr
    (by have hi : (i.1 : ℝ) + 1 ≤ 2 * (m : ℝ) := (by exact_mod_cast i.2); linarith)⟩

private def sepB (m : ℕ) (i : Fin (2 * m)) : Set.Icc (0 : ℝ) 1 :=
  ⟨(2 * (i.1 : ℝ) + 2) / (4 * (m : ℝ) + 2), by positivity, (div_le_one (by positivity)).mpr
    (by have hi : (i.1 : ℝ) + 1 ≤ 2 * (m : ℝ) := (by exact_mod_cast i.2); linarith)⟩

private lemma sepA_lt_sepB (m : ℕ) (i : Fin (2 * m)) : (sepA m i : ℝ) < (sepB m i : ℝ) :=
  div_lt_div_of_pos_right (by linarith) (by positivity)

private lemma sepB_lt_sepA {m : ℕ} {i j : Fin (2 * m)} (hij : i < j) :
    (sepB m i : ℝ) < (sepA m j : ℝ) :=
  div_lt_div_of_pos_right
    (by have hle : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := (by exact_mod_cast hij); linarith) (by positivity)

private lemma sepB_lt_one (m : ℕ) (i : Fin (2 * m)) : (sepB m i : ℝ) < 1 :=
  (div_lt_one (by positivity)).mpr
    (by have hi : (i.1 : ℝ) + 1 ≤ 2 * (m : ℝ) := (by exact_mod_cast i.2); linarith)

private def sepBox (m : ℕ) : ClopenBox (2 * m) := ⟨sepA m, sepB m, sepA_lt_sepB m⟩

private def sepGap (m : ℕ) (i : Fin (2 * m)) : DoubleArrow := upper (sepB m i) (sepB_lt_one m i)

private lemma lt_sepGap_of_mem_sepBox {m : ℕ} {x : Fin (2 * m) → DoubleArrow}
    (hx : x ∈ (sepBox m).toSet) (i : Fin (2 * m)) : x i < sepGap m i :=
  (hx i trivial).2.trans_lt (lower_lt_upper_of_le _ _ le_rfl)

private lemma sepGap_lt_of_mem_sepBox {m : ℕ} {x : Fin (2 * m) → DoubleArrow}
    (hx : x ∈ (sepBox m).toSet) {i j : Fin (2 * m)} (hij : i < j) : sepGap m i < x j := by
  have hlt : sepGap m i < upper (sepA m j) (lt_of_lt_of_le (sepA_lt_sepB m j) (sepB m j).2.2) :=
    DoubleArrow.lt_iff.mpr (Or.inl (sepB_lt_sepA hij))
  exact hlt.trans_le (hx j trivial).1

private lemma strictMono_of_mem_sepBox {m : ℕ} {x : Fin (2 * m) → DoubleArrow}
    (hx : x ∈ (sepBox m).toSet) : StrictMono x :=
  fun _ _ hij ↦ (lt_sepGap_of_mem_sepBox hx _).trans (sepGap_lt_of_mem_sepBox hx hij)

private lemma sepGap_notMem_intervalUnion {m : ℕ} {x : OrderedTuple DoubleArrow (2 * m)}
    (hx : x.1 ∈ (sepBox m).toSet) (i : Fin m) :
    sepGap m (finTwoMulAddOne i) ∉ x.intervalUnion := by
  rintro ⟨_, ⟨l, rfl⟩, hl₁, hl₂⟩; rcases le_or_gt l i with hli | hil
  · have hle : finTwoMulAddOne l ≤ finTwoMulAddOne i := by change 2 * l.1 + 1 ≤ 2 * i.1 + 1; omega
    exact lt_irrefl _ ((hl₂.trans (x.2 hle)).trans_lt (lt_sepGap_of_mem_sepBox hx _))
  · have hlt : finTwoMulAddOne i < finTwoMul l := by change 2 * i.1 + 1 < 2 * l.1; omega
    exact lt_irrefl _ ((sepGap_lt_of_mem_sepBox hx hlt).trans_le hl₁)

private lemma mem_Icc_of_Icc_subset_intervalUnion {m : ℕ}
    {x : OrderedTuple DoubleArrow (2 * m)} (hx : x.1 ∈ (sepBox m).toSet)
    {a b : DoubleArrow} (hab : a ≤ b) (hsub : Set.Icc a b ⊆ x.intervalUnion)
    {i : Fin m} (ha : a ∈ Set.Icc (x.1 (finTwoMul i)) (x.1 (finTwoMulAddOne i))) :
    b ∈ Set.Icc (x.1 (finTwoMul i)) (x.1 (finTwoMulAddOne i)) := by
  obtain ⟨_, ⟨l, rfl⟩, hl₁, hl₂⟩ := hsub ⟨hab, le_rfl⟩; rcases le_or_gt l i with hli | hil
  · have hle : finTwoMulAddOne l ≤ finTwoMulAddOne i := by change 2 * l.1 + 1 ≤ 2 * i.1 + 1; omega
    exact ⟨ha.1.trans hab, hl₂.trans (x.2 hle)⟩
  · have hlt : finTwoMulAddOne i < finTwoMul l := by change 2 * i.1 + 1 < 2 * l.1; omega
    have hgap : sepGap m (finTwoMulAddOne i) ∈ Set.Icc a b :=
      ⟨ha.2.trans (lt_sepGap_of_mem_sepBox hx _).le, (sepGap_lt_of_mem_sepBox hx hlt).le.trans hl₁⟩
    exact (sepGap_notMem_intervalUnion hx i (hsub hgap)).elim

private lemma eq_of_mem_sepBox_Icc {m : ℕ} {x : OrderedTuple DoubleArrow (2 * m)}
    (hx : x.1 ∈ (sepBox m).toSet) {p : DoubleArrow} {i j : Fin m}
    (hi : p ∈ Set.Icc (x.1 (finTwoMul i)) (x.1 (finTwoMulAddOne i)))
    (hj : p ∈ Set.Icc (x.1 (finTwoMul j)) (x.1 (finTwoMulAddOne j))) : i = j := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hij | hji
  · have hlt : finTwoMulAddOne i < finTwoMul j := by change 2 * i.1 + 1 < 2 * j.1; omega
    exact lt_irrefl p ((hi.2.trans_lt (strictMono_of_mem_sepBox hx hlt)).trans_le hj.1)
  · have hlt : finTwoMulAddOne j < finTwoMul i := by change 2 * j.1 + 1 < 2 * i.1; omega
    exact lt_irrefl p ((hj.2.trans_lt (strictMono_of_mem_sepBox hx hlt)).trans_le hi.1)

private lemma eq_of_mem_sepBox_of_intervalUnion_eq {m : ℕ}
    {x y : OrderedTuple DoubleArrow (2 * m)} (hx : x.1 ∈ (sepBox m).toSet)
    (hxy : x.intervalUnion = y.intervalUnion) : x = y := by
  have hy_sub : ∀ j : Fin m, ∃ i : Fin m,
      Set.Icc (y.1 (finTwoMul j)) (y.1 (finTwoMulAddOne j)) ⊆
        Set.Icc (x.1 (finTwoMul i)) (x.1 (finTwoMulAddOne i)) := fun j ↦ by
    have hsub : Set.Icc (y.1 (finTwoMul j)) (y.1 (finTwoMulAddOne j)) ⊆ x.intervalUnion :=
      hxy ▸ subset_iUnion (fun k ↦ Set.Icc (y.1 (finTwoMul k)) (y.1 (finTwoMulAddOne k))) j
    have hj_le := y.2 (finTwoMul_le_finTwoMulAddOne j)
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hsub ⟨le_rfl, hj_le⟩
    have hi' := mem_Icc_of_Icc_subset_intervalUnion hx hj_le hsub hi
    exact ⟨i, fun z hz ↦ ⟨hi.1.trans hz.1, hz.2.trans hi'.2⟩⟩
  choose φ hφ using hy_sub
  have hx_mem : ∀ i : Fin m, ∃ j : Fin m,
      x.1 (finTwoMul i) ∈ Set.Icc (y.1 (finTwoMul j)) (y.1 (finTwoMulAddOne j)) := fun i ↦ by
    have hmem : x.1 (finTwoMul i) ∈ y.intervalUnion :=
      hxy ▸ mem_iUnion.mpr ⟨i, le_rfl, x.2 (finTwoMul_le_finTwoMulAddOne i)⟩
    simpa only [OrderedTuple.intervalUnion_def, mem_iUnion] using hmem
  choose ψ hψ using hx_mem
  have hφψ : ∀ i : Fin m, φ (ψ i) = i := fun i ↦
    eq_of_mem_sepBox_Icc hx (hφ (ψ i) (hψ i)) ⟨le_rfl, x.2 (finTwoMul_le_finTwoMulAddOne i)⟩
  have hyx_even : ∀ i : Fin m, y.1 (finTwoMul (ψ i)) = x.1 (finTwoMul i) := fun i ↦ by
    have h2 : x.1 (finTwoMul i) ≤ y.1 (finTwoMul (ψ i)) := by
      have h := (hφ (ψ i) ⟨le_rfl, y.2 (finTwoMul_le_finTwoMulAddOne (ψ i))⟩).1; rwa [hφψ i] at h
    exact le_antisymm (hψ i).1 h2
  have hψ_strict : StrictMono ψ := fun i₁ i₂ hi ↦ by
    by_contra hnot
    have hle : finTwoMul (ψ i₂) ≤ finTwoMul (ψ i₁) := by
      have := not_lt.mp hnot; change 2 * (ψ i₂).1 ≤ 2 * (ψ i₁).1; omega
    have hlt : finTwoMul i₁ < finTwoMul i₂ := by change 2 * i₁.1 < 2 * i₂.1; omega
    have h1 : x.1 (finTwoMul i₂) ≤ x.1 (finTwoMul i₁) := by
      rw [← hyx_even i₂, ← hyx_even i₁]; exact y.2 hle
    exact lt_irrefl _ ((strictMono_of_mem_sepBox hx hlt).trans_le h1)
  let eψ : Fin m ≃o Fin m :=
    { Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_strict.injective) with
      map_rel_iff' := @fun a b ↦ hψ_strict.le_iff_le }
  have hψ_id : ∀ i : Fin m, ψ i = i :=
    fun i ↦ congrArg (fun e : Fin m ≃o Fin m ↦ e i) (Subsingleton.elim eψ (OrderIso.refl (Fin m)))
  have hφ_id : ∀ i : Fin m, φ i = i := fun i ↦ by have h := hφψ i; rwa [hψ_id i] at h
  have heven : ∀ i : Fin m, x.1 (finTwoMul i) = y.1 (finTwoMul i) := fun i ↦ by
    have h := (hyx_even i).symm; rwa [hψ_id i] at h
  have hodd : ∀ i : Fin m, x.1 (finTwoMulAddOne i) = y.1 (finTwoMulAddOne i) := fun i ↦ by
    have hmem : x.1 (finTwoMulAddOne i) ∈ y.intervalUnion :=
      hxy ▸ mem_iUnion.mpr ⟨i, x.2 (finTwoMul_le_finTwoMulAddOne i), le_rfl⟩
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hmem
    have hij : j = i := by
      have hj' := hφ j hj; rw [hφ_id j] at hj'
      exact eq_of_mem_sepBox_Icc hx hj' ⟨x.2 (finTwoMul_le_finTwoMulAddOne i), le_rfl⟩
    subst hij
    have h2 : y.1 (finTwoMulAddOne j) ≤ x.1 (finTwoMulAddOne j) := by
      have h := (hφ j ⟨y.2 (finTwoMul_le_finTwoMulAddOne j), le_rfl⟩).2; rwa [hφ_id j] at h
    exact le_antisymm hj.2 h2
  apply Subtype.ext; funext ⟨k, hk⟩; let i : Fin m := ⟨k / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
  · rw [show (⟨k, hk⟩ : Fin (2 * m)) = finTwoMul i from
      Fin.ext (by change k = 2 * (k / 2); omega), heven i]
  · rw [show (⟨k, hk⟩ : Fin (2 * m)) = finTwoMulAddOne i from
      Fin.ext (by change k = 2 * (k / 2) + 1; omega), hodd i]

private def sepTupleSet (m : ℕ) : Set (OrderedTuple DoubleArrow (2 * m)) :=
  Subtype.val ⁻¹' (sepBox m).toSet

private def sepQuotSet (m : ℕ) : Set (OrderedTupleIntervalQuotient DoubleArrow m) :=
  OrderedTupleIntervalQuotient.mk '' sepTupleSet m

private lemma preimage_sepQuotSet (m : ℕ) :
    OrderedTupleIntervalQuotient.mk ⁻¹' sepQuotSet m = sepTupleSet m := by
  ext y; simp only [mem_preimage, sepQuotSet, mem_image, OrderedTupleIntervalQuotient.mk_eq_mk_iff]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ eq_of_mem_sepBox_of_intervalUnion_eq hx hxy ▸ hx,
    fun hy ↦ ⟨y, hy, rfl⟩⟩

private lemma isOpen_sepQuotSet (m : ℕ) : IsOpen (sepQuotSet m) := by
  rw [← OrderedTupleIntervalQuotient.isQuotientMap_mk.isOpen_preimage, preimage_sepQuotSet]
  exact (sepBox m).isClopen_toSet.isOpen.preimage continuous_subtype_val

private noncomputable def sepQuotSetHomeomorphPi {m : ℕ} (hm : 1 ≤ m) :
    ↥(sepQuotSet m) ≃ₜ (Fin (2 * m) → DoubleArrow) := by
  have : T2Space (OrderedTupleIntervalQuotient DoubleArrow m) :=
    (orderedTupleIntervalQuotientHomeomorphCm (X := DoubleArrow) hm).symm.t2Space
  have : CompactSpace ↥(sepBox m).toSet :=
    isCompact_iff_compactSpace.mp (sepBox m).isClopen_toSet.isClosed.isCompact
  let f : ↥(sepBox m).toSet → ↥(sepQuotSet m) := fun x ↦
    ⟨OrderedTupleIntervalQuotient.mk ⟨x.1, (strictMono_of_mem_sepBox x.2).monotone⟩,
      ⟨⟨x.1, (strictMono_of_mem_sepBox x.2).monotone⟩, x.2, rfl⟩⟩
  have hf_cont : Continuous f :=
    (OrderedTupleIntervalQuotient.continuous_mk.comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hf_bij : Bijective f := by
    refine ⟨fun x y h ↦ ?_, fun ⟨q, x, hx, hxq⟩ ↦ ⟨⟨x.1, hx⟩, Subtype.ext hxq⟩⟩
    have hmk : OrderedTupleIntervalQuotient.mk ⟨x.1, (strictMono_of_mem_sepBox x.2).monotone⟩ =
        OrderedTupleIntervalQuotient.mk ⟨y.1, (strictMono_of_mem_sepBox y.2).monotone⟩ :=
      congrArg Subtype.val h
    have hxy := eq_of_mem_sepBox_of_intervalUnion_eq x.2
      (OrderedTupleIntervalQuotient.mk_eq_mk_iff.mp hmk)
    exact Subtype.ext (congrArg (fun z : OrderedTuple DoubleArrow (2 * m) ↦ z.1) hxy)
  exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
    hf_cont).symm.trans (sepBox m).homeomorphPi

private def initTupleSet (m : ℕ) (ε : Set.Icc (0 : ℝ) 1) (hε : (0 : ℝ) < (ε : ℝ)) :
    Set (OrderedTuple DoubleArrow (2 * m)) :=
  {x | ∀ k : Fin (2 * m), x.1 k ∈ clopenInterval 0 ε hε}

private def initQuotSet (m : ℕ) (ε : Set.Icc (0 : ℝ) 1) (hε : (0 : ℝ) < (ε : ℝ)) :
    Set (OrderedTupleIntervalQuotient DoubleArrow m) :=
  OrderedTupleIntervalQuotient.mk '' initTupleSet m ε hε

private lemma preimage_initQuotSet (m : ℕ) (ε : Set.Icc (0 : ℝ) 1) (hε : (0 : ℝ) < (ε : ℝ)) :
    OrderedTupleIntervalQuotient.mk ⁻¹' initQuotSet m ε hε = initTupleSet m ε hε := by
  ext y; simp only [mem_preimage, initQuotSet, mem_image, OrderedTupleIntervalQuotient.mk_eq_mk_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ k ↦ ?_, fun hy ↦ ⟨y, hy, rfl⟩⟩
  let i : Fin m := ⟨k.1 / 2, by omega⟩
  have hkle : k ≤ finTwoMulAddOne i := by change k.1 ≤ 2 * (k.1 / 2) + 1; omega
  have hy_mem : y.1 (finTwoMulAddOne i) ∈ x.intervalUnion :=
    hxy ▸ mem_iUnion.mpr ⟨i, y.2 (finTwoMul_le_finTwoMulAddOne i), le_rfl⟩
  obtain ⟨_, ⟨j, rfl⟩, _, hj₂⟩ := hy_mem
  exact ⟨by rw [upper_zero]; exact bot_le, (y.2 hkle).trans (hj₂.trans (hx (finTwoMulAddOne j)).2)⟩

private lemma isClopen_initQuotSet (m : ℕ) (ε : Set.Icc (0 : ℝ) 1) (hε : (0 : ℝ) < (ε : ℝ)) :
    IsClopen (initQuotSet m ε hε) := by
  have hcl : IsClopen (initTupleSet m ε hε) := by
    have heq : initTupleSet m ε hε =
        ⋂ k : Fin (2 * m), {x : OrderedTuple DoubleArrow (2 * m) |
          x.1 k ∈ clopenInterval 0 ε hε} := by ext x; simp [initTupleSet]
    rw [heq]; exact isClopen_iInter_of_finite fun k ↦
      (isClopen_clopenInterval 0 ε hε).preimage ((continuous_apply k).comp continuous_subtype_val)
  rw [← OrderedTupleIntervalQuotient.isQuotientMap_mk.isClopen_preimage, preimage_initQuotSet]
  exact hcl

private def rescaleTuple {m : ℕ} (ε : Set.Icc (0 : ℝ) 1) (hε : (0 : ℝ) < (ε : ℝ))
    (x : OrderedTuple DoubleArrow (2 * m)) : OrderedTuple DoubleArrow (2 * m) :=
  ⟨fun k ↦ ((clopenIntervalOrderIso 0 ε hε).symm (x.1 k)).1,
   fun _ _ hij ↦ (clopenIntervalOrderIso 0 ε hε).symm.monotone (x.2 hij)⟩

private lemma intervalUnion_rescaleTuple {m : ℕ} (ε : Set.Icc (0 : ℝ) 1) (hε : (0 : ℝ) < (ε : ℝ))
    (x : OrderedTuple DoubleArrow (2 * m)) :
    (rescaleTuple ε hε x).intervalUnion =
      (fun z ↦ ((clopenIntervalOrderIso 0 ε hε).symm z).1) '' x.intervalUnion := by
  let e := (clopenIntervalOrderIso 0 ε hε).symm
  ext w; simp only [OrderedTuple.intervalUnion_def, mem_iUnion, mem_Icc, mem_image, rescaleTuple]
  constructor
  · rintro ⟨i, h1, h2⟩
    have hw : w ∈ clopenInterval 0 ε hε := ⟨(e (x.1 (finTwoMul i))).2.1.trans h1,
      h2.trans (e (x.1 (finTwoMulAddOne i))).2.2⟩
    refine ⟨e.symm ⟨w, hw⟩, ⟨i, ?_, ?_⟩, congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)⟩
    · rw [← e.symm_apply_apply (x.1 (finTwoMul i))]
      exact e.symm.monotone (show e (x.1 (finTwoMul i)) ≤ ⟨w, hw⟩ from h1)
    · rw [← e.symm_apply_apply (x.1 (finTwoMulAddOne i))]
      exact e.symm.monotone (show ⟨w, hw⟩ ≤ e (x.1 (finTwoMulAddOne i)) from h2)
  · rintro ⟨z, ⟨i, h1, h2⟩, rfl⟩; exact ⟨i, e.monotone h1, e.monotone h2⟩

private noncomputable def homeomorphInitQuotSet {m : ℕ} (hm : 1 ≤ m)
    (ε : Set.Icc (0 : ℝ) 1) (hε : (0 : ℝ) < (ε : ℝ)) :
    OrderedTupleIntervalQuotient DoubleArrow m ≃ₜ ↥(initQuotSet m ε hε) := by
  have : CompactSpace (OrderedTupleIntervalQuotient DoubleArrow m) :=
    OrderedTupleIntervalQuotient.compactSpace m
  have : T2Space (OrderedTupleIntervalQuotient DoubleArrow m) :=
    (orderedTupleIntervalQuotientHomeomorphCm (X := DoubleArrow) hm).symm.t2Space
  let g : OrderedTuple DoubleArrow (2 * m) → ↥(initQuotSet m ε hε) := fun x ↦
    ⟨OrderedTupleIntervalQuotient.mk (rescaleTuple ε hε x),
      ⟨rescaleTuple ε hε x, fun k ↦ ((clopenIntervalOrderIso 0 ε hε).symm (x.1 k)).2, rfl⟩⟩
  have hg_cont : Continuous g :=
    (OrderedTupleIntervalQuotient.continuous_mk.comp (Continuous.subtype_mk (continuous_pi fun k ↦
      continuous_subtype_val.comp ((clopenIntervalHomeomorph 0 ε hε).symm.continuous.comp
        ((continuous_apply k).comp continuous_subtype_val))) _)).subtype_mk _
  have hg_rel : ∀ x y, orderedTupleIntervalSetoid DoubleArrow m x y → g x = g y := fun x y hxy ↦ by
    apply Subtype.ext
    rw [OrderedTupleIntervalQuotient.mk_eq_mk_iff, intervalUnion_rescaleTuple,
      intervalUnion_rescaleTuple, hxy]
  let f : OrderedTupleIntervalQuotient DoubleArrow m → ↥(initQuotSet m ε hε) :=
    Quotient.lift g hg_rel
  have hf_cont : Continuous f :=
    OrderedTupleIntervalQuotient.isQuotientMap_mk.continuous_iff.mpr hg_cont
  have hf_bij : Bijective f := by
    refine ⟨fun q₁ q₂ h ↦ ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := Quotient.mk_surjective q₁; obtain ⟨y, rfl⟩ := Quotient.mk_surjective q₂
      have hmk : OrderedTupleIntervalQuotient.mk (rescaleTuple ε hε x) =
          OrderedTupleIntervalQuotient.mk (rescaleTuple ε hε y) := congrArg Subtype.val h
      rw [OrderedTupleIntervalQuotient.mk_eq_mk_iff, intervalUnion_rescaleTuple,
        intervalUnion_rescaleTuple] at hmk
      have hinj : Injective (fun z ↦ ((clopenIntervalOrderIso 0 ε hε).symm z).1) :=
        Subtype.val_injective.comp (clopenIntervalOrderIso 0 ε hε).symm.injective
      exact OrderedTupleIntervalQuotient.mk_eq_mk_iff.mpr (hinj.image_injective hmk)
    · rintro ⟨_, y, hy, rfl⟩
      let x : OrderedTuple DoubleArrow (2 * m) :=
        ⟨fun k ↦ clopenIntervalOrderIso 0 ε hε ⟨y.1 k, hy k⟩,
         fun _ _ hij ↦ (clopenIntervalOrderIso 0 ε hε).monotone (y.2 hij)⟩
      have hxy : rescaleTuple ε hε x = y := by
        apply Subtype.ext; funext k
        exact congrArg Subtype.val ((clopenIntervalOrderIso 0 ε hε).symm_apply_apply ⟨y.1 k, hy k⟩)
      exact ⟨OrderedTupleIntervalQuotient.mk x,
        Subtype.ext (congrArg OrderedTupleIntervalQuotient.mk hxy)⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont

/-- **Lemma 4.7 (Quotient Form)** (Section 4, p. 5):
For any $m \ge 1$, if $\mathcal{C}_m(\mathbb{A})$ is homogeneous, then
$\Delta_{2m}(\mathbb{A})/{\approx}$ is homeomorphic to $\mathbb{A}^{2m}$. -/
theorem nonempty_intervalQuotient_homeomorph_pi_of_isTopologicallyHomogeneous_cm
    {m : ℕ} (hm : 1 ≤ m)
    (hHom : IsTopologicallyHomogeneous (ClosedIntervalUnionHyperspace DoubleArrow m)) :
    Nonempty (OrderedTupleIntervalQuotient DoubleArrow m ≃ₜ (Fin (2 * m) → DoubleArrow)) := by
  have : CompactSpace (OrderedTupleIntervalQuotient DoubleArrow m) :=
    OrderedTupleIntervalQuotient.compactSpace m
  have : T2Space (OrderedTupleIntervalQuotient DoubleArrow m) :=
    (orderedTupleIntervalQuotientHomeomorphCm (X := DoubleArrow) hm).symm.t2Space
  have hHomQ : IsTopologicallyHomogeneous (OrderedTupleIntervalQuotient DoubleArrow m) :=
    ((orderedTupleIntervalQuotientHomeomorphCm (X := DoubleArrow)
      hm).isTopologicallyHomogeneous_iff).mpr hHom
  let x₀ : OrderedTuple DoubleArrow (2 * m) :=
    ⟨(sepBox m).rep, (strictMono_of_mem_sepBox (sepBox m).rep_mem).monotone⟩
  let qbot := OrderedTupleIntervalQuotient.mk (OrderedTuple.const (2 * m) (⊥ : DoubleArrow))
  obtain ⟨h, hh⟩ := isTopologicallyHomogeneous_iff.mp hHomQ qbot
    (OrderedTupleIntervalQuotient.mk x₀)
  have hW_open : IsOpen (OrderedTupleIntervalQuotient.mk ⁻¹' (h ⁻¹' sepQuotSet m)) :=
    ((isOpen_sepQuotSet m).preimage h.continuous).preimage
      OrderedTupleIntervalQuotient.continuous_mk
  have hbot_mem : OrderedTuple.const (2 * m) (⊥ : DoubleArrow) ∈
      OrderedTupleIntervalQuotient.mk ⁻¹' (h ⁻¹' sepQuotSet m) := by
    change h qbot ∈ sepQuotSet m; rw [hh]; exact ⟨x₀, (sepBox m).rep_mem, rfl⟩
  obtain ⟨W', hW'_open, hW'_eq⟩ := isOpen_induced_iff.mp hW_open
  have hbot_W' : (fun _ : Fin (2 * m) ↦ (⊥ : DoubleArrow)) ∈ W' := by
    change (OrderedTuple.const (2 * m) (⊥ : DoubleArrow)).1 ∈ W'
    rw [← mem_preimage, hW'_eq]; exact hbot_mem
  obtain ⟨C, hbot_C, hC_sub⟩ := exists_clopenBox_subset hW'_open hbot_W'
  have hne : (Finset.univ : Finset (Fin (2 * m))).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  let ε : Set.Icc (0 : ℝ) 1 := Finset.univ.inf' hne C.b
  have hε0 : (0 : Set.Icc (0 : ℝ) 1) < ε := (Finset.lt_inf'_iff hne).mpr fun i _ ↦
    show (0 : ℝ) < (C.b i : ℝ) from lt_of_le_of_lt (C.a i).2.1 (C.lt i)
  have hε : (0 : ℝ) < (ε : ℝ) := hε0
  have h_sub : ∀ q ∈ initQuotSet m ε hε, h q ∈ sepQuotSet m := by
    rintro _ ⟨y, hy, rfl⟩
    have hy_C : y.1 ∈ C.toSet := fun i _ ↦ by
      have hCa : C.a i ≤ 0 := by
        change (C.a i : ℝ) ≤ 0
        have hle := coord_le_of_le (hbot_C i trivial).1; rwa [coord_upper, coord_bot] at hle
      exact clopenInterval_subset_clopenInterval (C.lt i) hε hCa
        (Finset.inf'_le C.b (Finset.mem_univ i)) (hy i)
    change y ∈ OrderedTupleIntervalQuotient.mk ⁻¹' (h ⁻¹' sepQuotSet m)
    rw [← hW'_eq]; exact hC_sub hy_C
  let e_pB := sepQuotSetHomeomorphPi hm
  let ψ : (Fin (2 * m) → DoubleArrow) → OrderedTupleIntervalQuotient DoubleArrow m :=
    fun w ↦ h.symm (e_pB.symm w).1
  have hψ_cont : Continuous ψ :=
    h.symm.continuous.comp (continuous_subtype_val.comp e_pB.symm.continuous)
  let V : Set (Fin (2 * m) → DoubleArrow) := ψ ⁻¹' initQuotSet m ε hε
  have hV_clopen : IsClopen V := (isClopen_initQuotSet m ε hε).preimage hψ_cont
  have hbot_init : qbot ∈ initQuotSet m ε hε :=
    ⟨OrderedTuple.const (2 * m) ⊥, fun _ ↦ by
      rw [OrderedTuple.const_apply, ← upper_zero]; exact upper_mem_clopenInterval 0 ε hε, rfl⟩
  have hV_ne : V.Nonempty := ⟨e_pB ⟨h qbot, h_sub qbot hbot_init⟩, by
    change h.symm (e_pB.symm (e_pB ⟨h qbot, h_sub qbot hbot_init⟩)).1 ∈ initQuotSet m ε hε
    simpa using hbot_init⟩
  have : CompactSpace ↥V := isCompact_iff_compactSpace.mp hV_clopen.isClosed.isCompact
  let ψV : ↥V → ↥(initQuotSet m ε hε) := fun w ↦ ⟨ψ w.1, w.2⟩
  have hψV_cont : Continuous ψV := (hψ_cont.comp continuous_subtype_val).subtype_mk _
  have hψV_bij : Bijective ψV := by
    refine ⟨fun w₁ w₂ heq ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have h1 : ψ w₁.1 = ψ w₂.1 := congrArg Subtype.val heq
      have h2 : e_pB.symm w₁.1 = e_pB.symm w₂.1 := Subtype.ext (h.symm.injective h1)
      exact Subtype.ext (e_pB.symm.injective h2)
    · refine ⟨⟨e_pB ⟨h q, h_sub q hq⟩, ?_⟩, Subtype.ext ?_⟩
      · change h.symm (e_pB.symm (e_pB ⟨h q, h_sub q hq⟩)).1 ∈ initQuotSet m ε hε; simpa using hq
      · change h.symm (e_pB.symm (e_pB ⟨h q, h_sub q hq⟩)).1 = q; simp
  let e_VpU : ↥V ≃ₜ ↥(initQuotSet m ε hε) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψV hψV_bij) hψV_cont
  obtain ⟨e_V⟩ := nonempty_homeomorph_pi_of_isClopen hV_clopen hV_ne
  exact ⟨(homeomorphInitQuotSet hm ε hε).trans (e_VpU.symm.trans e_V)⟩

/-- **Lemma 4.7** (Section 4, p. 5):
For any $m \ge 1$, if $\mathcal{C}_m(\mathbb{A})$ is homogeneous, then
$\mathcal{C}_m(\mathbb{A})$ is homeomorphic to $\mathbb{A}^{2m}$. -/
theorem nonempty_homeomorph_pi_of_isTopologicallyHomogeneous_cm
    {m : ℕ} (hm : 1 ≤ m)
    (hHom : IsTopologicallyHomogeneous (ClosedIntervalUnionHyperspace DoubleArrow m)) :
    Nonempty (ClosedIntervalUnionHyperspace DoubleArrow m ≃ₜ (Fin (2 * m) → DoubleArrow)) := by
  obtain ⟨e⟩ := nonempty_intervalQuotient_homeomorph_pi_of_isTopologicallyHomogeneous_cm hm hHom
  exact ⟨(orderedTupleIntervalQuotientHomeomorphCm (X := DoubleArrow) hm).symm.trans e⟩

end Lemma4_7

end Papers.arxiv_2404_13741
