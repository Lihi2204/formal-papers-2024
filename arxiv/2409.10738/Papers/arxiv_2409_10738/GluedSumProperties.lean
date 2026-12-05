module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Herrmann, Dale R. Worley,
   "S-Glued sums of lattices", arXiv:2409.10738, https://arxiv.org/abs/2409.10738. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10738.GluedSum
public import PaperLib.Order.Lattice.ModularHeightTwo

import Mathlib.Tactic.FinCases

/-!
# Section 2 (Part II) & Translator's Notes 1–2: Lattice Structure, Theorem 2.1, Addendum 2.2

Formalizes the remainder of Section 2 and Translator's Notes 1–2 of Christian Herrmann,
*S-Glued sums of lattices* (`arXiv:2409.10738`, translated by Dale R. Worley), under standard Lean
axioms: (15)–(16*), `latticeTotal`, Theorem 2.1, Addendum 2.2, and Translator's Notes 1–2.

## Source correspondence

- `Herr1973a-en.v3.tex`, Section 2 (pp. 4–7), Theorem 2.1, Addendum 2.2, and (15)–(16*).
- `Herr1973a-en.v3.tex`, Translator's Notes 1 & 2 (pp. 21–22), Figs. `fig:3by3`,
  `fig:infinite-length-parts`, `fig:infinite-length-sum`, and `fig:overlap`.
-/

public section

namespace Papers.arxiv_2409_10738

open scoped SGluedSystem

private lemma finiteDimensionalOrder_of_krullDim_le {α : Type*} [Preorder α] [Nonempty α]
    {k : ℕ} (hk : Order.krullDim α ≤ k) : FiniteDimensionalOrder α :=
  Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mpr
    ⟨Order.krullDim_ne_bot_iff.mpr inferInstance,
      (lt_of_le_of_lt hk (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top k))).ne⟩

private lemma finiteDimensionalOrder_of_finite {α : Type*} [Preorder α] [Nonempty α] [Finite α] :
    FiniteDimensionalOrder α :=
  have _ := Fintype.ofFinite α
  finiteDimensionalOrder_of_krullDim_le (Order.krullDim_lt_coe_iff.mpr LTSeries.length_lt_card).le

namespace SGluedSystem

section LatticeConstruction

variable {S : Type*} [Lattice S] {α : Type*} (sys : SGluedSystem S α)

private lemma botTotal_mem_carrier (x : S) : (sys.botTotal x).1 ∈ sys.carrier x :=
  sys.botTotal_coe x ▸ sys.fiberBot_mem x
private lemma topTotal_mem_carrier (x : S) : (sys.topTotal x).1 ∈ sys.carrier x :=
  sys.topTotal_coe x ▸ sys.fiberTop_mem x
private lemma botTotal_le_of_mem {x : S} {a : sys.Total} (ha : a.1 ∈ sys.carrier x) :
    sys.botTotal x ≤ a :=
  sys.total_le_iff_sumLe.mpr (sys.sumLe_of_fiberLe (botTotal_coe sys x ▸ sys.fiberBot_fiberLe ha))
private lemma le_topTotal_of_mem {x : S} {a : sys.Total} (ha : a.1 ∈ sys.carrier x) :
    a ≤ sys.topTotal x :=
  sys.total_le_iff_sumLe.mpr (sys.sumLe_of_fiberLe (topTotal_coe sys x ▸ sys.fiberLe_fiberTop ha))
private lemma subtype_lt_iff_total_lt {x : S} {a b : sys.Total}
    (ha : a.1 ∈ sys.carrier x) (hb : b.1 ∈ sys.carrier x) :
    (⟨a.1, ha⟩ : sys.carrier x) < ⟨b.1, hb⟩ ↔ a < b := by
  have h1 : sys.ofFiber x ⟨a.1, ha⟩ = a := Subtype.ext (by simp)
  have h2 : sys.ofFiber x ⟨b.1, hb⟩ = b := Subtype.ext (by simp)
  simpa [h1, h2] using ((sys.ofFiberOrderEmbedding x).lt_iff_lt
    (a := ⟨a.1, ha⟩) (b := ⟨b.1, hb⟩)).symm
private lemma isLUB_pair_iff {P : Type*} [Preorder P] {a b c : P} :
    IsLUB {a, b} c ↔ a ≤ c ∧ b ≤ c ∧ ∀ e, a ≤ e → b ≤ e → c ≤ e :=
  ⟨fun h ↦ ⟨h.1 (by simp), h.1 (by simp),
      fun _ ha hb ↦ h.2 fun _ hz ↦ hz.elim (· ▸ ha) (· ▸ hb)⟩,
   fun ⟨ha, hb, hl⟩ ↦ ⟨fun _ hz ↦ hz.elim (· ▸ ha) (· ▸ hb),
      fun _ he ↦ hl _ (he (by simp)) (he (by simp))⟩⟩
private lemma isGLB_of_dual_isLUB {a b d : sys.Total}
    (h : IsLUB {sys.toDualTotal a, sys.toDualTotal b} (sys.toDualTotal d)) : IsGLB {a, b} d := by
  obtain ⟨h1, h2, h3⟩ := isLUB_pair_iff.mp h
  exact (isLUB_pair_iff (P := sys.Totalᵒᵈ)).mpr ⟨sys.dual_sumLe_iff.mp h1,
    sys.dual_sumLe_iff.mp h2, fun _ ha hb ↦
      sys.dual_sumLe_iff.mp (h3 _ (sys.dual_sumLe_iff.mpr ha) (sys.dual_sumLe_iff.mpr hb))⟩

section LatticeOps
variable [FiniteDimensionalOrder S]

/-- Step lemma for **Statement (15)**: if $x \prec y$ and $a \in L_x$, then
$a \sqcup_x 0_y \in L_x \cap L_y$ and is $\sup_L(a, 0_y)$. -/
lemma covBy_step_sup_botTotal (hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s))
    {x y : S} (hxy : x ⋖ y) {a : sys.Total} (hax : a.1 ∈ sys.carrier x) :
    ∃ c : sys.Total, c.1 ∈ sys.carrier y ∧ IsLUB {a, sys.botTotal y} c := by
  obtain ⟨⟨h0y_x, h0y_y⟩, _⟩ := sys.inter_eq_Icc hxy.le (sys.glued_covBy_nonempty x y hxy)
  have h0y_x' : (sys.botTotal y).1 ∈ sys.carrier x := by simpa using h0y_x
  exact ⟨sys.supTotal x hax h0y_x', sys.glued_filter_mem_of_le hxy.le h0y_y (by
    rw [supTotal_coe, ← botTotal_coe]; exact sys.fiberLe_fiberSup_right x hax h0y_x'),
    sys.isLUB_of_mem hfin x hax h0y_x'⟩

/-- **Statement (15)**: if $x \le y$ and $a \in L_x$, there exists $d \in L_y$ which is
$\sup_L(a, 0_y)$. -/
theorem exists_isLUB_botTotal_of_le (hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s))
    {x y : S} (hxy : x ≤ y) {a : sys.Total} (hax : a.1 ∈ sys.carrier x) :
    ∃ d : sys.Total, d.1 ∈ sys.carrier y ∧ IsLUB {a, sys.botTotal y} d := by
  have h0x := sys.botTotal_mem_carrier x
  refine covBy_induction_right
    (P := fun u ↦ ∃ d : sys.Total, d.1 ∈ sys.carrier u ∧ IsLUB {a, sys.botTotal u} d)
    ⟨sys.supTotal x hax h0x, by rw [supTotal_coe]; exact sys.fiberSup_mem x hax h0x,
      sys.isLUB_of_mem hfin x hax h0x⟩ (fun u v _ huv _ ⟨d, hdu, hd_lub⟩ ↦ ?_) hxy
  obtain ⟨c, hcv, hc_lub⟩ := sys.covBy_step_sup_botTotal hfin huv hdu
  obtain ⟨hd1, _, hd2⟩ := isLUB_pair_iff.mp hd_lub
  obtain ⟨hc1, hc2, hc3⟩ := isLUB_pair_iff.mp hc_lub
  exact ⟨c, hcv, isLUB_pair_iff.mpr ⟨hd1.trans hc1, hc2, fun e hae h0e ↦
    hc3 e (hd2 e hae ((sys.botTotal_mono huv.le).trans h0e)) h0e⟩⟩

/-- **Statement (15*)**: if $x \le y$ and $b \in L_y$, there exists $d \in L_x$ which is
$\inf_L(b, 1_x)$. -/
theorem exists_isGLB_topTotal_of_le (hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s))
    {x y : S} (hxy : x ≤ y) {b : sys.Total} (hby : b.1 ∈ sys.carrier y) :
    ∃ d : sys.Total, d.1 ∈ sys.carrier x ∧ IsGLB {b, sys.topTotal x} d := by
  have _ := finiteDimensionalOrder_orderDual S
  obtain ⟨d', hd'x, hd'_lub⟩ := sys.dual.exists_isLUB_botTotal_of_le
    (sys.dual_finiteDimensionalOrder hfin) (x := OrderDual.toDual y) (y := OrderDual.toDual x)
    hxy (a := sys.toDualTotal b) (by simpa using hby)
  exact ⟨sys.ofDualTotal d', by simpa using hd'x,
    sys.isGLB_of_dual_isLUB (by simpa [sys.toDualTotal_topTotal] using hd'_lub)⟩

/-- **Statement (16)** (existence of $\sup_L(a, b)$): for any $a, b \in L$, $\sup_L(a, b)$
exists in `sys.Total`. -/
theorem exists_isLUB_total (hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s))
    (a b : sys.Total) : ∃ s : sys.Total, IsLUB {a, b} s := by
  obtain ⟨x, hax⟩ := sys.exists_mem_carrier a; obtain ⟨y, hby⟩ := sys.exists_mem_carrier b
  obtain ⟨d₁, hd₁_sup, hd₁⟩ := sys.exists_isLUB_botTotal_of_le hfin le_sup_left hax
  obtain ⟨d₂, hd₂_sup, hd₂⟩ := sys.exists_isLUB_botTotal_of_le hfin le_sup_right hby
  obtain ⟨h1a, _, h1u⟩ := isLUB_pair_iff.mp hd₁; obtain ⟨h2b, _, h2u⟩ := isLUB_pair_iff.mp hd₂
  obtain ⟨hs1, hs2, hsu⟩ := isLUB_pair_iff.mp (sys.isLUB_of_mem hfin (x ⊔ y) hd₁_sup hd₂_sup)
  have h0 : ∀ e, a ≤ e → b ≤ e → sys.botTotal (x ⊔ y) ≤ e := fun e hae hbe ↦
    (isLUB_pair_iff.mp (sys.isLUB_botTotal x y)).2.2 e
      ((sys.botTotal_le_of_mem hax).trans hae) ((sys.botTotal_le_of_mem hby).trans hbe)
  exact ⟨sys.supTotal (x ⊔ y) hd₁_sup hd₂_sup, isLUB_pair_iff.mpr
    ⟨h1a.trans hs1, h2b.trans hs2, fun e hae hbe ↦ hsu e (h1u e hae (h0 e hae hbe))
      (h2u e hbe (h0 e hae hbe))⟩⟩

/-- **Statement (16*)** (existence of $\inf_L(a, b)$): for any $a, b \in L$, $\inf_L(a, b)$
exists in `sys.Total`. -/
theorem exists_isGLB_total (hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s))
    (a b : sys.Total) : ∃ i : sys.Total, IsGLB {a, b} i := by
  have _ := finiteDimensionalOrder_orderDual S
  obtain ⟨u, hu⟩ := sys.dual.exists_isLUB_total (sys.dual_finiteDimensionalOrder hfin)
    (sys.toDualTotal a) (sys.toDualTotal b)
  exact ⟨sys.ofDualTotal u, sys.isGLB_of_dual_isLUB (by simpa using hu)⟩

/-- Lattice structure on `sys.Total` (`Theorem 2.1`). -/
@[expose, instance_reducible]
noncomputable def latticeTotal (hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)) :
    Lattice sys.Total where
  sup a b := (sys.exists_isLUB_total hfin a b).choose
  le_sup_left a b := (sys.exists_isLUB_total hfin a b).choose_spec.1 (by simp)
  le_sup_right a b := (sys.exists_isLUB_total hfin a b).choose_spec.1 (by simp)
  sup_le _ _ _ h₁ h₂ := (sys.exists_isLUB_total hfin _ _).choose_spec.2
    (by rintro z (rfl | rfl) <;> assumption)
  inf a b := (sys.exists_isGLB_total hfin a b).choose
  inf_le_left a b := (sys.exists_isGLB_total hfin a b).choose_spec.1 (by simp)
  inf_le_right a b := (sys.exists_isGLB_total hfin a b).choose_spec.1 (by simp)
  le_inf _ _ _ h₁ h₂ := (sys.exists_isGLB_total hfin _ _).choose_spec.2
    (by rintro z (rfl | rfl) <;> assumption)

end LatticeOps

/-- Scoped `Lattice` instance on `sys.Total` (`Theorem 2.1`). -/
noncomputable scoped instance instLatticeTotal [FiniteDimensionalOrder S]
    [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)] : Lattice sys.Total :=
  sys.latticeTotal hfin

private lemma covBy_botTotal_mem_left {x y : S} (hxy : x ⋖ y) :
    (sys.botTotal y).1 ∈ sys.carrier x := by
  obtain ⟨⟨h0, _⟩, _, _, _⟩ := sys.inter_eq_Icc hxy.le (sys.glued_covBy_nonempty x y hxy)
  simpa using h0

private lemma covBy_topTotal_mem_right {x y : S} (hxy : x ⋖ y) :
    (sys.topTotal x).1 ∈ sys.carrier y := by
  obtain ⟨_, ⟨_, h1⟩, _, _⟩ := sys.inter_eq_Icc hxy.le (sys.glued_covBy_nonempty x y hxy)
  simpa using h1

private lemma covBy_supTotal_mem_right {x y : S} (hxy : x ⋖ y) {a : sys.Total}
    (hax : a.1 ∈ sys.carrier x) :
    (sys.supTotal x hax (sys.covBy_botTotal_mem_left hxy)).1 ∈ sys.carrier y := by
  obtain ⟨⟨_, h1⟩, _, _, _⟩ := sys.inter_eq_Icc hxy.le (sys.glued_covBy_nonempty x y hxy)
  rw [supTotal_coe]
  exact sys.glued_filter_mem_of_le hxy.le h1
    (by simpa [← botTotal_coe] using
      sys.fiberLe_fiberSup_right x hax (sys.covBy_botTotal_mem_left hxy))

private lemma covBy_infTotal_mem_left {x y : S} (hxy : x ⋖ y) {b : sys.Total}
    (hby : b.1 ∈ sys.carrier y) :
    (sys.infTotal y (sys.covBy_topTotal_mem_right hxy) hby).1 ∈ sys.carrier x := by
  obtain ⟨_, ⟨h0, _⟩, _, _⟩ := sys.inter_eq_Icc hxy.le (sys.glued_covBy_nonempty x y hxy)
  rw [infTotal_coe]
  exact sys.glued_ideal_mem_of_le hxy.le h0
    (by simpa [← topTotal_coe] using
      sys.fiberInf_fiberLe_left y (sys.covBy_topTotal_mem_right hxy) hby)

/-- Recursive left-fold of fiber joins along a covering chain $x_0 \prec x_1 \prec \cdots
\prec x_n$ in $S$: computes $(\cdots((a \sqcup_{x_0} 0_{x_1}) \sqcup_{x_1} 0_{x_2}) \cdots)
\sqcup_{x_{n-1}} 0_{x_n}$. -/
noncomputable def covByPrefixSup :
    ∀ (n : ℕ) (xs : Fin (n + 1) → S),
      (∀ i : Fin n, xs i.castSucc ⋖ xs i.succ) →
      ∀ (a : sys.Total), a.1 ∈ sys.carrier (xs 0) → sys.Total
  | 0, _, _, a, _ => a
  | n + 1, xs, hcov, a, ha =>
    covByPrefixSup n (fun i ↦ xs i.succ)
      (fun i ↦ by simpa [Fin.castSucc_succ] using hcov i.succ)
      (sys.supTotal (xs 0) ha (sys.covBy_botTotal_mem_left (hcov 0)))
      (sys.covBy_supTotal_mem_right (hcov 0) ha)

/-- Membership of `covByPrefixSup` in the terminal fiber $L_{x_n}$. -/
lemma covByPrefixSup_mem :
    ∀ (n : ℕ) (xs : Fin (n + 1) → S)
      (hcov : ∀ i : Fin n, xs i.castSucc ⋖ xs i.succ)
      (a : sys.Total) (ha : a.1 ∈ sys.carrier (xs 0)),
      (sys.covByPrefixSup n xs hcov a ha).1 ∈ sys.carrier (xs (Fin.last n))
  | 0, _, _, _, ha => ha
  | n + 1, xs, hcov, a, ha =>
    covByPrefixSup_mem n (fun i ↦ xs i.succ)
      (fun i ↦ by simpa [Fin.castSucc_succ] using hcov i.succ)
      (sys.supTotal (xs 0) ha (sys.covBy_botTotal_mem_left (hcov 0)))
      (sys.covBy_supTotal_mem_right (hcov 0) ha)

private noncomputable def covBySuffixInfAux :
    ∀ (n : ℕ) (xs : Fin (n + 1) → S),
      (∀ i : Fin n, xs i.castSucc ⋖ xs i.succ) →
      ∀ (b : sys.Total), b.1 ∈ sys.carrier (xs (Fin.last n)) →
      { c : sys.Total // c.1 ∈ sys.carrier (xs 0) }
  | 0, _, _, b, hb => ⟨b, hb⟩
  | n + 1, xs, hcov, b, hb =>
    let tail := covBySuffixInfAux n (fun i ↦ xs i.succ)
      (fun i ↦ by simpa [Fin.castSucc_succ] using hcov i.succ) b hb
    ⟨sys.infTotal (xs 1) (sys.covBy_topTotal_mem_right (hcov 0)) tail.2,
      sys.covBy_infTotal_mem_left (hcov 0) tail.2⟩

/-- Recursive right-fold of fiber meets along a covering chain $x_0 \prec x_1 \prec \cdots
\prec x_n$ in $S$: computes $1_{x_0} \sqcap_{x_1} (1_{x_1} \sqcap_{x_2} \cdots
(1_{x_{n-1}} \sqcap_{x_n} b) \cdots)$. -/
noncomputable def covBySuffixInf (n : ℕ) (xs : Fin (n + 1) → S)
    (hcov : ∀ i : Fin n, xs i.castSucc ⋖ xs i.succ)
    (b : sys.Total) (hb : b.1 ∈ sys.carrier (xs (Fin.last n))) : sys.Total :=
  (sys.covBySuffixInfAux n xs hcov b hb).1

/-- Membership of `covBySuffixInf` in the initial fiber $L_{x_0}$. -/
lemma covBySuffixInf_mem (n : ℕ) (xs : Fin (n + 1) → S)
    (hcov : ∀ i : Fin n, xs i.castSucc ⋖ xs i.succ)
    (b : sys.Total) (hb : b.1 ∈ sys.carrier (xs (Fin.last n))) :
    (sys.covBySuffixInf n xs hcov b hb).1 ∈ sys.carrier (xs 0) :=
  (sys.covBySuffixInfAux n xs hcov b hb).2

section LatticeFormulas
variable [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]

/-- **Statement (13)** as a lattice identity: $0_x \sqcup 0_y = 0_{x \vee y}$ in `sys.Total`. -/
theorem botTotal_sup_botTotal (x y : S) : sys.botTotal x ⊔ sys.botTotal y = sys.botTotal (x ⊔ y) :=
  isLUB_pair.unique (sys.isLUB_botTotal x y)
/-- **Statement (13*)** as a lattice identity: $1_x \sqcap 1_y = 1_{x \wedge y}$ in `sys.Total`. -/
theorem topTotal_inf_topTotal (x y : S) : sys.topTotal x ⊓ sys.topTotal y = sys.topTotal (x ⊓ y) :=
  isGLB_pair.unique (sys.isGLB_topTotal x y)
/-- **Statement (14)** as a lattice identity: for $a, b \in L_x$, $a \sqcup b = a \sqcup_x b$. -/
theorem sup_eq_supTotal_of_mem (x : S) {a b : sys.Total}
    (hax : a.1 ∈ sys.carrier x) (hbx : b.1 ∈ sys.carrier x) :
    a ⊔ b = sys.supTotal x hax hbx := isLUB_pair.unique (sys.isLUB_of_mem hfin x hax hbx)
/-- **Statement (14*)** as a lattice identity: for $a, b \in L_x$, $a \sqcap b = a \sqcap_x b$. -/
theorem inf_eq_infTotal_of_mem (x : S) {a b : sys.Total}
    (hax : a.1 ∈ sys.carrier x) (hbx : b.1 ∈ sys.carrier x) :
    a ⊓ b = sys.infTotal x hax hbx := isGLB_pair.unique (sys.isGLB_of_mem hfin x hax hbx)

private lemma covByPrefixSup_eq_sup :
    ∀ (n : ℕ) (xs : Fin (n + 1) → S)
      (hcov : ∀ i : Fin n, xs i.castSucc ⋖ xs i.succ)
      (a : sys.Total) (ha : a.1 ∈ sys.carrier (xs 0)),
      sys.covByPrefixSup n xs hcov a ha = a ⊔ sys.botTotal (xs (Fin.last n))
  | 0, xs, _, a, ha => by
    change a = a ⊔ sys.botTotal (xs 0)
    exact (sup_eq_left.mpr (sys.botTotal_le_of_mem ha)).symm
  | n + 1, xs, hcov, a, ha => by
    let xs' : Fin (n + 1) → S := fun i ↦ xs i.succ
    have hcov' : ∀ i : Fin n, xs' i.castSucc ⋖ xs' i.succ :=
      fun i ↦ by simpa [xs', Fin.castSucc_succ] using hcov i.succ
    have ih := covByPrefixSup_eq_sup n xs' hcov'
      (sys.supTotal (xs 0) ha (sys.covBy_botTotal_mem_left (hcov 0)))
      (sys.covBy_supTotal_mem_right (hcov 0) ha)
    have h01 : sys.botTotal (xs 1) ≤ sys.botTotal (xs (Fin.last (n + 1))) := by
      have hmono : Monotone (fun i : Fin (n + 2) ↦ sys.botTotal (xs i)) :=
        fun i j hij ↦ sys.botTotal_mono (Fin.monotone_iff_le_succ.mpr
          (fun k ↦ (hcov k).le) hij)
      exact hmono (Nat.succ_le_succ (Nat.zero_le _))
    change sys.covByPrefixSup n xs' hcov'
      (sys.supTotal (xs 0) ha (sys.covBy_botTotal_mem_left (hcov 0)))
      (sys.covBy_supTotal_mem_right (hcov 0) ha) = a ⊔ sys.botTotal (xs (Fin.last (n + 1)))
    rw [ih, ← sys.sup_eq_supTotal_of_mem (xs 0) ha (sys.covBy_botTotal_mem_left (hcov 0)),
      show xs (Fin.succ 0) = xs 1 from rfl,
      show xs' (Fin.last n) = xs (Fin.last (n + 1)) from rfl,
      sup_assoc, sup_eq_right.mpr h01]

/-- **Statement (15)**: if $x_0 \prec x_1 \prec \cdots \prec x_n$ in $S$ ($n \ge 0$),
$a \in L_{x_0}$, and $b \in L_{x_n}$, then
$\sup_L(a, b) = ((\cdots((a \sqcup_{x_0} 0_{x_1}) \sqcup_{x_1} 0_{x_2}) \cdots)
\sqcup_{x_{n-1}} 0_{x_n}) \sqcup_{x_n} b$. -/
theorem sup_eq_covByChainSup (n : ℕ) (xs : Fin (n + 1) → S)
    (hcov : ∀ i : Fin n, xs i.castSucc ⋖ xs i.succ)
    {a b : sys.Total} (ha : a.1 ∈ sys.carrier (xs 0))
    (hb : b.1 ∈ sys.carrier (xs (Fin.last n))) :
    a ⊔ b = sys.supTotal (xs (Fin.last n)) (sys.covByPrefixSup_mem n xs hcov a ha) hb := by
  rw [← sys.sup_eq_supTotal_of_mem (xs (Fin.last n)) (sys.covByPrefixSup_mem n xs hcov a ha) hb,
    sys.covByPrefixSup_eq_sup, sup_assoc,
    sup_eq_right.mpr (sys.botTotal_le_of_mem hb)]

private lemma covBySuffixInf_eq_inf :
    ∀ (n : ℕ) (xs : Fin (n + 1) → S)
      (hcov : ∀ i : Fin n, xs i.castSucc ⋖ xs i.succ)
      (b : sys.Total) (hb : b.1 ∈ sys.carrier (xs (Fin.last n))),
      sys.covBySuffixInf n xs hcov b hb = sys.topTotal (xs 0) ⊓ b
  | 0, xs, _, b, hb => by
    change b = sys.topTotal (xs 0) ⊓ b
    exact (inf_eq_right.mpr (sys.le_topTotal_of_mem hb)).symm
  | n + 1, xs, hcov, b, hb => by
    let xs' : Fin (n + 1) → S := fun i ↦ xs i.succ
    have hcov' : ∀ i : Fin n, xs' i.castSucc ⋖ xs' i.succ :=
      fun i ↦ by simpa [xs', Fin.castSucc_succ] using hcov i.succ
    have ih : sys.covBySuffixInf n xs' hcov' b hb = sys.topTotal (xs 1) ⊓ b :=
      covBySuffixInf_eq_inf n xs' hcov' b hb
    change sys.infTotal (xs 1) (sys.covBy_topTotal_mem_right (hcov 0))
      (sys.covBySuffixInf_mem n xs' hcov' b hb) = sys.topTotal (xs 0) ⊓ b
    rw [← sys.inf_eq_infTotal_of_mem (xs 1) (sys.covBy_topTotal_mem_right (hcov 0))
      (sys.covBySuffixInf_mem n xs' hcov' b hb),
      ih, ← inf_assoc,
      show xs (Fin.castSucc 0) = xs 0 from rfl,
      inf_eq_left.mpr (sys.topTotal_mono (show xs 0 ≤ xs 1 from (hcov 0).le))]

/-- **Statement (15*)**: if $x_0 \prec x_1 \prec \cdots \prec x_n$ in $S$ ($n \ge 0$),
$a \in L_{x_0}$, and $b \in L_{x_n}$, then
$\inf_L(a, b) = a \sqcap_{x_0} (1_{x_0} \sqcap_{x_1} (1_{x_1} \sqcap_{x_2} \cdots
(1_{x_{n-1}} \sqcap_{x_n} b) \cdots))$. -/
theorem inf_eq_covByChainInf (n : ℕ) (xs : Fin (n + 1) → S)
    (hcov : ∀ i : Fin n, xs i.castSucc ⋖ xs i.succ)
    {a b : sys.Total} (ha : a.1 ∈ sys.carrier (xs 0))
    (hb : b.1 ∈ sys.carrier (xs (Fin.last n))) :
    a ⊓ b = sys.infTotal (xs 0) ha (sys.covBySuffixInf_mem n xs hcov b hb) := by
  rw [← sys.inf_eq_infTotal_of_mem (xs 0) ha (sys.covBySuffixInf_mem n xs hcov b hb),
    sys.covBySuffixInf_eq_inf, ← inf_assoc,
    inf_eq_left.mpr (sys.le_topTotal_of_mem ha)]

/-- **Statement (16)** as a lattice identity: for $a \in L_x$ and $b \in L_y$,
$a \sqcup b = (a \sqcup 0_{x \vee y}) \sqcup_{x \vee y} (b \sqcup 0_{x \vee y})$. -/
theorem sup_eq_sup_botTotal {x y : S} {a b : sys.Total}
    (hax : a.1 ∈ sys.carrier x) (hby : b.1 ∈ sys.carrier y) :
    ∃ (ha' : (a ⊔ sys.botTotal (x ⊔ y)).1 ∈ sys.carrier (x ⊔ y))
      (hb' : (b ⊔ sys.botTotal (x ⊔ y)).1 ∈ sys.carrier (x ⊔ y)),
      a ⊔ b = sys.supTotal (x ⊔ y) ha' hb' := by
  obtain ⟨_, hd₁, hl₁⟩ := sys.exists_isLUB_botTotal_of_le hfin le_sup_left hax
  obtain ⟨_, hd₂, hl₂⟩ := sys.exists_isLUB_botTotal_of_le hfin le_sup_right hby
  refine ⟨isLUB_pair.unique hl₁ ▸ hd₁, isLUB_pair.unique hl₂ ▸ hd₂, ?_⟩
  conv_rhs => rw [← sys.sup_eq_supTotal_of_mem (x ⊔ y) _ _, sup_assoc,
    sup_left_comm (sys.botTotal (x ⊔ y)), ← sup_assoc, sup_idem, ← sys.botTotal_sup_botTotal,
    sup_eq_left.mpr (sup_le_sup (sys.botTotal_le_of_mem hax) (sys.botTotal_le_of_mem hby))]

/-- **Statement (16*)** as a lattice identity: for $a \in L_x$ and $b \in L_y$,
$a \sqcap b = (a \sqcap 1_{x \wedge y}) \sqcap_{x \wedge y} (b \sqcap 1_{x \wedge y})$. -/
theorem inf_eq_inf_topTotal {x y : S} {a b : sys.Total}
    (hax : a.1 ∈ sys.carrier x) (hby : b.1 ∈ sys.carrier y) :
    ∃ (ha' : (a ⊓ sys.topTotal (x ⊓ y)).1 ∈ sys.carrier (x ⊓ y))
      (hb' : (b ⊓ sys.topTotal (x ⊓ y)).1 ∈ sys.carrier (x ⊓ y)),
      a ⊓ b = sys.infTotal (x ⊓ y) ha' hb' := by
  obtain ⟨_, hd₁, hl₁⟩ := sys.exists_isGLB_topTotal_of_le hfin inf_le_left hax
  obtain ⟨_, hd₂, hl₂⟩ := sys.exists_isGLB_topTotal_of_le hfin inf_le_right hby
  refine ⟨isGLB_pair.unique hl₁ ▸ hd₁, isGLB_pair.unique hl₂ ▸ hd₂, ?_⟩
  conv_rhs => rw [← sys.inf_eq_infTotal_of_mem (x ⊓ y) _ _, inf_assoc,
    inf_left_comm (sys.topTotal (x ⊓ y)), ← inf_assoc, inf_idem, ← sys.topTotal_inf_topTotal,
    inf_eq_left.mpr (inf_le_inf (sys.le_topTotal_of_mem hax) (sys.le_topTotal_of_mem hby))]

end LatticeFormulas
end LatticeConstruction

section Theorem21AndAddendum22

variable {S : Type*} [Lattice S] {α : Type*} (sys : SGluedSystem S α)

/-- **Theorem 2.1 (covering characterization)**: $a \prec b$ in `sys.Total` iff $a \prec_x b$ for
some $x \in S$. -/
theorem covBy_total_iff {a b : sys.Total} : a ⋖ b ↔ ∃ x : S, sys.fiberCovBy x a.1 b.1 := by
  refine ⟨fun hab ↦ ?_, fun ⟨x, hcov⟩ ↦ ?_⟩
  · obtain ⟨r₀, hr₀⟩ := sys.exists_mem_carrier a
    obtain ⟨r, hr₀r, hc⟩ := (sys.sumLe_iff_chain_of_mem hr₀).mp hab.le
    obtain ⟨x, c, _, hac_lt, hcb⟩ := sys.exists_first_lt_of_increasingChain hc hr₀r hr₀ hab.ne
    have hax := sys.fiberLt_mem_left hac_lt; have hcx := sys.fiberLt_mem_right hac_lt
    have hac := sys.subtype_lt_of_fiberLt hac_lt hax hcx
    obtain rfl : c = b :=
      (eq_or_lt_of_le hcb).resolve_right (hab.2 ((sys.subtype_lt_iff_total_lt hax hcx).mp hac))
    exact ⟨x, sys.fiberCovBy_of_subtype_covBy hax hcx ⟨hac, fun d had hdc ↦ by
      have ha_eq : sys.ofFiberOrderEmbedding x ⟨a.1, hax⟩ = a := Subtype.ext (by simp)
      have hc_eq : sys.ofFiberOrderEmbedding x ⟨c.1, hcx⟩ = c := Subtype.ext (by simp)
      exact hab.2 (ha_eq ▸ (sys.ofFiberOrderEmbedding x).lt_iff_lt.mpr had)
        (hc_eq ▸ (sys.ofFiberOrderEmbedding x).lt_iff_lt.mpr hdc)⟩⟩
  · have hax := sys.fiberCovBy_mem_left hcov; have hbx := sys.fiberCovBy_mem_right hcov
    have hcov' := sys.subtype_covBy_of_fiberCovBy hcov hax hbx
    refine ⟨(sys.subtype_lt_iff_total_lt hax hbx).mp hcov'.1, fun c hac hcb ↦ ?_⟩
    obtain ⟨hcx, _, _⟩ := sys.mem_and_fiberLe_of_sumLe_of_sumLe hac.le hcb.le hax hbx
    exact hcov'.2 (c := ⟨c.1, hcx⟩) ((sys.subtype_lt_iff_total_lt hax hcx).mpr hac)
      ((sys.subtype_lt_iff_total_lt hcx hbx).mpr hcb)

/-- **Theorem 2.1 (interval property)**: $c \in L_x$ iff $0_x \le c \le 1_x$ in `sys.Total`. -/
theorem mem_carrier_iff_mem_Icc (x : S) (c : sys.Total) :
    c.1 ∈ sys.carrier x ↔ sys.botTotal x ≤ c ∧ c ≤ sys.topTotal x :=
  ⟨fun hcx ↦ ⟨sys.botTotal_le_of_mem hcx, sys.le_topTotal_of_mem hcx⟩, fun ⟨h0c, hc1⟩ ↦
    (sys.mem_and_fiberLe_of_sumLe_of_sumLe h0c hc1
      (sys.botTotal_mem_carrier x) (sys.topTotal_mem_carrier x)).1⟩

section FiberSublattice
variable [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]

/-- **Theorem 2.1 (interval sublattice)**: each fiber $L_x$ forms a `Sublattice` of `sys.Total`. -/
noncomputable def fiberSublattice (x : S) : Sublattice sys.Total where
  carrier := {c : sys.Total | c.1 ∈ sys.carrier x}
  supClosed' _ ha _ hb := by simp [Set.mem_ofPred_eq, sys.sup_eq_supTotal_of_mem x ha hb]
  infClosed' _ ha _ hb := by simp [Set.mem_ofPred_eq, sys.inf_eq_infTotal_of_mem x ha hb]
lemma fiberSublattice_def (x : S) :
    (sys.fiberSublattice x : Set sys.Total) = {c : sys.Total | c.1 ∈ sys.carrier x} := by rfl
@[simp] lemma mem_fiberSublattice {x : S} {c : sys.Total} :
    c ∈ sys.fiberSublattice x ↔ c.1 ∈ sys.carrier x := by rfl

/-- Order isomorphism between `sys.fiberSublattice x` and the fiber `sys.carrier x`. -/
noncomputable def fiberSublattice_orderIso (x : S) : sys.fiberSublattice x ≃o sys.carrier x where
  toFun p := ⟨p.1.1, p.2⟩
  invFun a := ⟨sys.ofFiber x a, by simp [a.2]⟩
  left_inv _ := Subtype.ext (Subtype.ext (by simp))
  right_inv _ := Subtype.ext (by simp)
  map_rel_iff' {p q} := by
    change (⟨p.1.1, _⟩ : sys.carrier x) ≤ ⟨q.1.1, _⟩ ↔ p.1 ≤ q.1
    rw [sys.le_total_iff_fiberLe p.2 q.2]
    exact ⟨fun h ↦ sys.fiberLe_of_subtype_le _ _ h, fun h ↦ sys.subtype_le_of_fiberLe h _ _⟩
@[simp] lemma fiberSublattice_orderIso_coe (x : S) (p : sys.fiberSublattice x) :
    (sys.fiberSublattice_orderIso x p).1 = p.1.1 := by rfl
@[simp] lemma fiberSublattice_orderIso_symm_coe (x : S) (a : sys.carrier x) :
    ((sys.fiberSublattice_orderIso x).symm a).1 = sys.ofFiber x a := by rfl

end FiberSublattice

private lemma exists_mem_le_of_sumLe {a b : sys.Total} {y : S}
    (hab : sys.SumLe a b) (hby : b.1 ∈ sys.carrier y) : ∃ s : S, s ≤ y ∧ a.1 ∈ sys.carrier s := by
  rw [sys.sumLe_iff] at hab
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨y, le_rfl, hby⟩
  | @head _ _ hstep _ ih =>
    obtain ⟨s, hsy, hms⟩ := ih; rcases (sys.stepLe_iff _ _).mp hstep with ⟨z, hzm⟩
    exact ⟨z ⊓ s, inf_le_right.trans hsy, sys.glued_ideal_mem_of_le inf_le_left
      (sys.glued_inter_subset z s ⟨sys.fiberLe_mem_right hzm, hms⟩).1 hzm⟩

section ChainConditions
variable [FiniteDimensionalOrder S]

private noncomputable def minFiber (a : sys.Total) : S :=
  ((wellFoundedLT_of_finiteDimensionalOrder S).has_min
    {x : S | a.1 ∈ sys.carrier x} (sys.exists_mem_carrier a)).choose
private lemma minFiber_spec (a : sys.Total) :
    a.1 ∈ sys.carrier (sys.minFiber a) ∧ ∀ y, a.1 ∈ sys.carrier y → ¬ y < sys.minFiber a :=
  ((wellFoundedLT_of_finiteDimensionalOrder S).has_min
    {x : S | a.1 ∈ sys.carrier x} (sys.exists_mem_carrier a)).choose_spec
private lemma minFiber_le {a : sys.Total} {y : S} (hay : a.1 ∈ sys.carrier y) :
    sys.minFiber a ≤ y :=
  by_contra fun hnot ↦ (sys.minFiber_spec a).2 (sys.minFiber a ⊓ y)
    (sys.glued_inter_subset (sys.minFiber a) y ⟨(sys.minFiber_spec a).1, hay⟩).1
    (inf_lt_left.mpr hnot)
private lemma minFiber_mono : Monotone sys.minFiber := fun _ _ hab ↦
  let ⟨_, hsb, has⟩ :=
    sys.exists_mem_le_of_sumLe (sys.total_le_iff_sumLe.mp hab) (sys.minFiber_spec _).1
  (sys.minFiber_le has).trans hsb

/-- **Theorem 2.1 (ACC)**: `sys.Total` always satisfies the ascending chain condition
`WellFoundedGT` when `S` and all fibers `sys.carrier s` are finite-dimensional. -/
theorem wellFoundedGT_total (hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)) :
    WellFoundedGT sys.Total := by
  rw [WellFoundedGT, wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨_, ⟨N, rfl⟩, hmax⟩ := (wellFoundedGT_of_finiteDimensionalOrder S).has_min
    (Set.range fun n ↦ sys.minFiber (f n)) ⟨_, ⟨0, rfl⟩⟩
  have hf_le : ∀ n : ℕ, f N ≤ f (N + n) := Nat.rec le_rfl fun k ih ↦ ih.trans (hf (N + k)).le
  have hmem : ∀ n : ℕ, (f (N + n)).1 ∈ sys.carrier (sys.minFiber (f N)) := fun n ↦
    (eq_of_le_of_not_lt (sys.minFiber_mono (hf_le n))
      fun hlt ↦ hmax _ ⟨N + n, rfl⟩ hlt).symm ▸ (sys.minFiber_spec (f (N + n))).1
  exact (wellFounded_iff_isEmpty_descending_chain.mp
    (wellFoundedGT_of_finiteDimensionalOrder (sys.carrier (sys.minFiber (f N))))).false
    ⟨fun n ↦ ⟨(f (N + n)).1, hmem n⟩, fun n ↦ (sys.subtype_lt_iff_total_lt (hmem n)
      (hmem (n + 1))).mpr (by simpa [Nat.add_assoc] using hf (N + n))⟩

/-- **Theorem 2.1 (DCC)**: `sys.Total` always satisfies the descending chain condition
`WellFoundedLT` when `S` and all fibers `sys.carrier s` are finite-dimensional. -/
theorem wellFoundedLT_total (hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)) :
    WellFoundedLT sys.Total := by
  have _ := finiteDimensionalOrder_orderDual S
  refine Subrelation.wf (r := InvImage (· > ·) sys.toDualTotal) (fun {a b} hab ↦ ?_)
    (InvImage.wf sys.toDualTotal
      (sys.dual.wellFoundedGT_total (sys.dual_finiteDimensionalOrder hfin)))
  exact lt_of_le_of_ne (sys.dual_sumLe_iff.mpr hab.le) fun heq ↦ hab.ne
    (Subtype.ext (by simpa [toDualTotal_coe] using congrArg Subtype.val heq)).symm

/-- **Theorem 2.1 (Herrmann's uniform length bound, p. 4)**: if `Order.krullDim S ≤ l` and
`∀ s, Order.krullDim (sys.carrier s) ≤ k`, then `Order.krullDim sys.Total ≤ k * (l + 1)` and
`FiniteDimensionalOrder sys.Total`. -/
theorem krullDim_total_le_of_uniform_bound {l k : ℕ}
    (hl : Order.krullDim S ≤ l) (hk : ∀ s : S, Order.krullDim (sys.carrier s) ≤ k) :
    Order.krullDim sys.Total ≤ ↑(k * (l + 1)) ∧ FiniteDimensionalOrder sys.Total := by
  classical
  have hht_lt : ∀ u : S, Order.height u < ⊤ := fun u ↦ lt_of_le_of_lt
    (WithBot.coe_le_coe.mp ((Order.height_le_krullDim u).trans hl)) (WithTop.coe_lt_top l)
  have hcast (u : S) : ((Order.height u).toNat : ℕ∞) = Order.height u :=
    ENat.natCast_toNat (hht_lt u).ne
  have hlen : ∀ p : LTSeries sys.Total, p.length ≤ k * (l + 1) := fun p ↦ by
    let f : Fin (p.length + 1) → S := fun i ↦ sys.minFiber (p i)
    have hf_mono : Monotone f := fun _ _ hij ↦ sys.minFiber_mono (p.monotone hij)
    have hbound : ∀ i : ℕ, ∀ hi : i < p.length + 1,
        i ≤ k * ((Order.height (f ⟨i, hi⟩)).toNat + 1) := by
      intro i; induction i using Nat.strongRecOn with | ind i ih =>
        intro hi; rcases Nat.eq_zero_or_pos i with rfl | _; · exact Nat.zero_le _
        let s := f ⟨i, hi⟩
        have hex : ∃ j : ℕ, ∃ hj : j ≤ i, f ⟨j, Nat.lt_of_le_of_lt hj hi⟩ = s := ⟨i, le_rfl, rfl⟩
        let j := Nat.find hex; have hj_le := (Nat.find_spec hex).1
        have hfj : f ⟨j, Nat.lt_of_le_of_lt hj_le hi⟩ = s := (Nat.find_spec hex).2
        have hslice : ∀ {a b : Fin (p.length + 1)}, a ≤ b → b ≤ ⟨i, hi⟩ → f a = s →
            (p b).1 ∈ sys.carrier s := fun {a b} ha hb hfa ↦
          (le_antisymm (hf_mono hb) (hfa ▸ hf_mono ha) : f b = s) ▸ (sys.minFiber_spec (p b)).1
        rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
        · let q : LTSeries (sys.carrier s) := LTSeries.mk i (fun t ↦ ⟨(p ⟨t.1, by omega⟩).1,
            hslice (Fin.mk_le_mk.mpr (hj0 ▸ Nat.zero_le t.1)) (Fin.mk_le_mk.mpr (by omega)) hfj⟩)
            fun _ _ ht ↦
              (sys.subtype_lt_iff_total_lt _ _).mpr (p.strictMono (Fin.mk_lt_mk.mpr ht))
          exact (Nat.cast_le.mp ((Order.LTSeries.length_le_krullDim q).trans (hk s))).trans
            (Nat.le_mul_of_pos_right k (Nat.succ_pos _))
        · obtain ⟨j', hj'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj_pos)
          have hj'_lt : j' < i := by omega
          have hj'1_le : j' + 1 ≤ i := by omega
          have hfj' : f ⟨j' + 1, Nat.lt_of_le_of_lt hj'1_le hi⟩ = s := by
            simpa [j, hj'_eq] using hfj
          have hfj'_lt : f ⟨j', Nat.lt_of_lt_of_le hj'_lt hi.le⟩ < s := lt_of_le_of_ne
            (hf_mono (Fin.mk_le_mk.mpr hj'_lt.le))
            fun heq ↦ (Nat.find_min hex (m := j') (by omega)) ⟨hj'_lt.le, heq⟩
          have htoNat_lt : (Order.height (f ⟨j', Nat.lt_of_lt_of_le hj'_lt hi.le⟩)).toNat <
              (Order.height s).toNat := Nat.cast_lt (α := ℕ∞).mp
            ((hcast _).symm ▸ (hcast s).symm ▸ Order.height_strictMono hfj'_lt (hht_lt _))
          obtain ⟨y, _, hys⟩ := exists_le_covBy_of_lt hfj'_lt
          obtain ⟨⟨h0s_y, _⟩, _⟩ := sys.inter_eq_Icc hys.le (sys.glued_covBy_nonempty y s hys)
          have hbot_lt : sys.botTotal s < p ⟨j' + 1, Nat.lt_of_le_of_lt hj'1_le hi⟩ :=
            lt_of_le_of_ne (sys.botTotal_le_of_mem (hslice le_rfl (Fin.mk_le_mk.mpr hj'1_le) hfj'))
              fun h ↦ hys.lt.not_ge <| by
                have hm : (p ⟨j' + 1, Nat.lt_of_le_of_lt hj'1_le hi⟩).1 ∈ sys.carrier y :=
                  congrArg Subtype.val h ▸ (by simpa using h0s_y : (sys.botTotal s).1 ∈ _)
                simpa [s, f, hfj'] using sys.minFiber_le hm
          let q : LTSeries (sys.carrier s) := LTSeries.mk (i - j')
            (fun t ↦ if ht : t.1 = 0 then ⟨(sys.botTotal s).1, sys.botTotal_mem_carrier s⟩
              else ⟨(p ⟨j' + t.1, by omega⟩).1,
                hslice (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega)) hfj'⟩)
            (Fin.strictMono_iff_lt_succ.mpr fun ⟨r, hr⟩ ↦ by
              dsimp only; rcases r with _ | r
              · simp only [Fin.val_castSucc, ↓reduceDIte, Fin.val_succ, zero_add, one_ne_zero]
                exact (sys.subtype_lt_iff_total_lt (sys.botTotal_mem_carrier s) _).mpr <| by
                  simpa using hbot_lt
              · simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_eq_zero_iff, one_ne_zero,
                  and_false, ↓reduceDIte]
                exact (sys.subtype_lt_iff_total_lt _ _).mpr
                  (p.strictMono (Fin.mk_lt_mk.mpr (by omega))))
          have hih' : j' ≤ k * (Order.height s).toNat :=
            (ih j' hj'_lt (Nat.lt_of_lt_of_le hj'_lt hi.le)).trans (Nat.mul_le_mul_left k htoNat_lt)
          have htail : i - j' ≤ k :=
            Nat.cast_le.mp ((Order.LTSeries.length_le_krullDim q).trans (hk s))
          change i ≤ k * ((Order.height s).toNat + 1); rw [Nat.mul_succ]; omega
    exact (hbound p.length (Nat.lt_succ_self _)).trans (Nat.mul_le_mul_left k
      (Nat.succ_le_succ (Nat.cast_le (α := ℕ∞).mp ((hcast _).symm ▸
        WithBot.coe_le_coe.mp ((Order.height_le_krullDim _).trans hl)))))
  have hkrull : Order.krullDim sys.Total ≤ ↑(k * (l + 1)) :=
    iSup_le fun p ↦ Nat.cast_le.mpr (hlen p)
  obtain ⟨s₀⟩ := LTSeries.nonempty_of_finiteDimensionalOrder S
  have : Nonempty sys.Total := ⟨sys.botTotal s₀⟩
  exact ⟨hkrull, finiteDimensionalOrder_of_krullDim_le hkrull⟩

end ChainConditions

section Addendum22
variable [FiniteDimensionalOrder S] [hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)]

/-- **Addendum 2.2 ($\sup$-homomorphism)**: $x \mapsto 0_x$ is a `SupHom` from $S$ into
`sys.Total`. -/
noncomputable def botSupHom : SupHom S sys.Total where
  toFun := sys.botTotal; map_sup' a b := (sys.botTotal_sup_botTotal a b).symm
lemma botSupHom_def : (sys.botSupHom : S → sys.Total) = sys.botTotal := by rfl
@[simp] lemma botSupHom_apply (x : S) : sys.botSupHom x = sys.botTotal x := by rfl

/-- **Addendum 2.2 ($\inf$-homomorphism)**: $x \mapsto 1_x$ is an `InfHom` from $S$ into
`sys.Total`. -/
noncomputable def topInfHom : InfHom S sys.Total where
  toFun := sys.topTotal; map_inf' a b := (sys.topTotal_inf_topTotal a b).symm
lemma topInfHom_def : (sys.topInfHom : S → sys.Total) = sys.topTotal := by rfl
@[simp] lemma topInfHom_apply (x : S) : sys.topInfHom x = sys.topTotal x := by rfl

/-- **Addendum 2.2 (injectivity under strong monotonicity, Translator's Note 2)**: if `sys` is
strongly monotone, then $x \mapsto 0_x$ is injective. -/
theorem botSupHom_injective (hmono : sys.IsStronglyMonotone) :
    Function.Injective sys.botSupHom := by
  have hle_eq : ∀ u v : S, sys.botTotal (u ⊔ v) = sys.botTotal u → u = u ⊔ v := fun u v hsup ↦ by
    by_contra hne
    obtain ⟨w, huw, hw_le⟩ := exists_covBy_le_of_lt (lt_of_le_of_ne le_sup_left hne)
    refine ((sys.isStronglyMonotone_iff.mp hmono) huw).2 fun a ha ↦
      sys.inter_subset_of_le_of_le huw.le hw_le ⟨ha, by_contra fun hnsub ↦
        absurd hsup.symm ((sys.botTotal_lt_iff le_sup_left).mpr
          ⟨lt_of_le_of_ne le_sup_left hne, fun h ↦ hnsub (h ha)⟩).ne⟩
  intro x y heq; have heq' : sys.botTotal x = sys.botTotal y := heq
  have hsup : sys.botTotal (x ⊔ y) = sys.botTotal x := by
    rw [← sys.botTotal_sup_botTotal x y, ← heq', sup_idem]
  exact (hle_eq x y hsup).trans
    (by rw [sup_comm]; exact (hle_eq y x (by rw [sup_comm]; exact hsup.trans heq')).symm)

/-- **Addendum 2.2 (dual injectivity under strong monotonicity, Translator's Note 2)**: if `sys`
is strongly monotone, then $x \mapsto 1_x$ is injective. -/
theorem topInfHom_injective (hmono : sys.IsStronglyMonotone) :
    Function.Injective sys.topInfHom := by
  have _ := finiteDimensionalOrder_orderDual S; let _ := sys.dual_finiteDimensionalOrder hfin
  intro x y hxy
  refine OrderDual.toDual.injective (sys.dual.botSupHom_injective ?_ <| by
    simp only [botSupHom_apply, ← sys.toDualTotal_topTotal]; exact congrArg sys.toDualTotal hxy)
  simp only [sys.dual.isStronglyMonotone_iff, dual_carrier]
  exact fun _ _ h ↦ ((sys.isStronglyMonotone_iff.mp hmono) (toDual_covBy_toDual_iff.mp h)).symm

end Addendum22
end Theorem21AndAddendum22
end SGluedSystem

section TranslatorsNoteFigures
open SGluedSystem
private def iccGluedSystem {S α : Type*} [Lattice S] [Lattice α] (lo hi : S → α)
    (hle : ∀ s, lo s ≤ hi s) (hlo : Monotone lo) (hhi : Monotone hi)
    (hcov : ∀ x y, x ⋖ y → lo y ≤ hi x) (hinf_hi : ∀ x y, hi x ⊓ hi y ≤ hi (x ⊓ y))
    (hsup_lo : ∀ x y, lo (x ⊔ y) ≤ lo x ⊔ lo y) : SGluedSystem S α where
  carrier s := Set.Icc (lo s) (hi s); instLattice _ := inferInstance
  instBoundedOrder s :=
    { top := ⟨hi s, hle s, le_rfl⟩, le_top := (·.2.2),
      bot := ⟨lo s, le_rfl, hle s⟩, bot_le := (·.2.1) }
  glued_filter_ideal _ _ hxy hne := let ⟨w, hwx, hwy⟩ := hne
    ⟨Order.isPFilter_of_forall_inf ⟨⟨w, hwx⟩, hwy⟩
        (fun _ b ha hab ↦ ⟨ha.1.trans hab, b.2.2.trans (hhi hxy)⟩)
        (fun a _ ha hb ↦ ⟨le_inf ha.1 hb.1, inf_le_left.trans (a.2.2.trans (hhi hxy))⟩),
      Order.isIdeal_of_forall_sup ⟨⟨w, hwy⟩, hwx⟩
        (fun a b hab hb ↦ ⟨(hlo hxy).trans a.2.1, (show a.1 ≤ b.1 from hab).trans hb.2⟩)
        (fun a b ha hb ↦ ⟨(hlo hxy).trans (a.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1)),
          sup_le ha.2 hb.2⟩)⟩
  glued_order_compat _ _ _ _ _ _ _ _ _ := Iff.rfl
  glued_covBy_nonempty x y hxy := ⟨lo y, ⟨hlo hxy.le, hcov x y hxy⟩, ⟨le_rfl, hle y⟩⟩
  glued_inter_subset x y _ ha :=
    ⟨⟨(hlo inf_le_left).trans ha.1.1, (le_inf ha.1.2 ha.2.2).trans (hinf_hi x y)⟩,
      ⟨(hsup_lo x y).trans (sup_le ha.1.1 ha.2.1), ha.1.2.trans (hhi le_sup_left)⟩⟩

private def fin3StepIso (b : Bool) :
    {x : Fin 3 // (if b then (1 : Fin 3) else 0) ≤ x ∧ x ≤ (if b then 2 else 1)} ≃o Bool where
  toFun p := decide (p.1 ≠ if b then 1 else 0)
  invFun q := ⟨if b then (if q then 2 else 1) else (if q then 1 else 0),
    by cases b <;> cases q <;> decide⟩
  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext
    (by cases b <;> fin_cases x <;> first | rfl | exact absurd hx (by decide))
  right_inv q := by cases b <;> cases q <;> rfl
  map_rel_iff' {p q} := by
    rcases p with ⟨x, hx⟩; rcases q with ⟨y, hy⟩
    change (decide (x ≠ if b then 1 else 0) ≤ decide (y ≠ if b then 1 else 0)) ↔ x ≤ y
    cases b <;> fin_cases x <;> fin_cases y <;>
      first | exact absurd hx (by decide) | exact absurd hy (by decide) | (clear hx hy; decide)

/-- **Translator's Note 1 (`fig:3by3`, p. 21)**: over $S = \mathrm{Bool} \times \mathrm{Bool}$,
gluing four copies of $\mathrm{Bool} \times \mathrm{Bool}$ yields an $S$-glued system whose sum is
finite-dimensional and order-isomorphic to $\mathrm{Fin}\ 3 \times \mathrm{Fin}\ 3$. -/
theorem fig_3by3_gluedSystem :
    ∃ sys : SGluedSystem (Bool × Bool) (Fin 3 × Fin 3),
      (∀ s : Bool × Bool, Nonempty (@OrderIso (sys.carrier s) (Bool × Bool)
        (sys.instFiberLattice s).toLE _)) ∧
      @FiniteDimensionalOrder sys.Total sys.instPartialOrderTotal.toPreorder ∧
      Nonempty (@OrderIso sys.Total (Fin 3 × Fin 3) sys.instPartialOrderTotal.toLE _) := by
  let lo : Bool × Bool → Fin 3 × Fin 3 := fun s ↦ (if s.1 then 1 else 0, if s.2 then 1 else 0)
  let hi : Bool × Bool → Fin 3 × Fin 3 := fun s ↦ (if s.1 then 2 else 1, if s.2 then 2 else 1)
  let sys := iccGluedSystem lo hi (by decide) (fun _ _ h ↦ by decide +revert)
    (fun _ _ h ↦ by decide +revert) (fun x y _ ↦ (by decide : ∀ a b, lo b ≤ hi a) x y)
    (by decide) (by decide)
  have hfib : ∀ s : Bool × Bool,
      Nonempty (@OrderIso (sys.carrier s) (Bool × Bool) (sys.instFiberLattice s).toLE _) :=
    fun ⟨b₁, b₂⟩ ↦ let f₁ := fin3StepIso b₁; let f₂ := fin3StepIso b₂
    ⟨{ toFun := fun p ↦ (f₁ ⟨p.1.1, p.2.1.1, p.2.2.1⟩, f₂ ⟨p.1.2, p.2.1.2, p.2.2.2⟩)
       invFun := fun q ↦ ⟨((f₁.symm q.1).1, (f₂.symm q.2).1),
         ⟨⟨(f₁.symm q.1).2.1, (f₂.symm q.2).2.1⟩, ⟨(f₁.symm q.1).2.2, (f₂.symm q.2).2.2⟩⟩⟩
       left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext
         (congrArg Subtype.val (f₁.left_inv ⟨_, h.1.1, h.2.1⟩))
         (congrArg Subtype.val (f₂.left_inv ⟨_, h.1.2, h.2.2⟩)))
       right_inv := fun ⟨q₁, q₂⟩ ↦ Prod.ext (f₁.right_inv q₁) (f₂.right_inv q₂)
       map_rel_iff' := fun {p q} ↦ and_congr
         (f₁.map_rel_iff (a := ⟨_, p.2.1.1, p.2.2.1⟩) (b := ⟨_, q.2.1.1, q.2.2.1⟩))
         (f₂.map_rel_iff (a := ⟨_, p.2.1.2, p.2.2.2⟩) (b := ⟨_, q.2.1.2, q.2.2.2⟩)) }⟩
  have hself : ∀ p : Fin 3 × Fin 3, p ∈ sys.carrier (decide (p.1 = 2), decide (p.2 = 2)) :=
    fun ⟨x, y⟩ ↦ by fin_cases x <;> fin_cases y <;> exact ⟨by decide, by decide⟩
  have hm : ∀ x₁ x₂ : Fin 3, x₁ ≤ x₂ → let m := max x₁ 1 ⊓ x₂
      ((if decide (x₁ = 2) then (1 : Fin 3) else 0) ≤ m ∧ m ≤ (if decide (x₁ = 2) then 2 else 1)) ∧
      ((if decide (x₂ = 2) then (1 : Fin 3) else 0) ≤ m ∧ m ≤ (if decide (x₂ = 2) then 2 else 1)) :=
    fun x₁ x₂ h ↦ by fin_cases x₁ <;> fin_cases x₂ <;> first | exact absurd h (by decide) | decide
  have hiso : @OrderIso sys.Total (Fin 3 × Fin 3) sys.instPartialOrderTotal.toLE _ :=
    { toFun := (·.1), invFun := fun p ↦ sys.mkTotal _ (hself p)
      left_inv := fun _ ↦ Subtype.ext (sys.mkTotal_coe _ _)
      right_inv := fun _ ↦ sys.mkTotal_coe _ _
      map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ by
        let sa := (decide (a.1.1 = 2), decide (a.1.2 = 2))
        let sb := (decide (b.1.1 = 2), decide (b.1.2 = 2))
        let m : Fin 3 × Fin 3 := (a.1 ⊔ (1, 1)) ⊓ b.1
        have hx := hm a.1.1 b.1.1 h.1; have hy := hm a.1.2 b.1.2 h.2
        have hm3 : m ∈ sys.carrier sa := ⟨⟨hx.1.1, hy.1.1⟩, ⟨hx.1.2, hy.1.2⟩⟩
        have hm4 : m ∈ sys.carrier sb := ⟨⟨hx.2.1, hy.2.1⟩, ⟨hx.2.2, hy.2.2⟩⟩
        let mm := sys.mkTotal sa hm3; have hm_eq : mm.1 = m := sys.mkTotal_coe _ _
        exact sys.total_le_iff_sumLe.mpr (sys.sumLe_trans
          (sys.sumLe_of_fiberLe (sys.fiberLe_of_subtype_le (hself a.1) (hm_eq.symm ▸ hm3)
            (Subtype.mk_le_mk.mpr (hm_eq.symm ▸ le_inf le_sup_left h))))
          (sys.sumLe_of_fiberLe (sys.fiberLe_of_subtype_le (hm_eq.symm ▸ hm4) (hself b.1)
            (Subtype.mk_le_mk.mpr (hm_eq.symm ▸ (inf_le_right : m ≤ b.1)))))),
        fun h ↦ by
          have hgen := (sys.sumLe_iff _ _).mp (sys.total_le_iff_sumLe.mp h); clear h
          induction hgen with | refl => exact le_rfl | @tail _ _ _ hstep ih =>
            rcases (sys.stepLe_iff _ _).mp hstep with ⟨_, hs⟩
            exact ih.trans (Subtype.mk_le_mk.mp (sys.subtype_le_of_fiberLe hs
              (sys.fiberLe_mem_left hs) (sys.fiberLe_mem_right hs)))⟩ }
  exact ⟨sys, hfib, @finiteDimensionalOrder_of_finite _ sys.instPartialOrderTotal.toPreorder
    ⟨sys.mkTotal (false, false) (hself (0, 0))⟩ (Finite.of_equiv _ hiso.toEquiv.symm), ⟨hiso⟩⟩

private lemma krullDim_modularM_le {I : Type*} : Order.krullDim (ModularM I) ≤ 2 := by
  rw [Order.krullDim]; refine iSup_le fun p ↦ Nat.cast_le.mpr (by_contra fun hgt ↦ ?_)
  have hlen : 2 < p.length := Nat.lt_of_not_ge hgt
  have h01 : p ⟨0, by omega⟩ < p ⟨1, by omega⟩ := p.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : p ⟨1, by omega⟩ < p ⟨2, by omega⟩ := p.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h23 : p ⟨2, by omega⟩ < p ⟨3, by omega⟩ := p.strictMono (Fin.mk_lt_mk.mpr (by omega))
  rcases hp1 : p ⟨1, by omega⟩ with _ | i | _
  · exact not_lt_bot (hp1 ▸ h01)
  · rcases hp2 : p ⟨2, by omega⟩ with _ | j | _
    · exact not_lt_bot (hp2 ▸ h12)
    · rcases ModularM.le_def.mp (hp1 ▸ hp2 ▸ h12.le) with h | h | h
      · cases h
      · cases h
      · exact h12.ne (hp1.trans (h.trans hp2.symm))
    · exact not_top_lt (hp2 ▸ h23)
  · exact not_top_lt (hp1 ▸ h12)

/-- Ambient carrier for Translator's Note 1 (`fig:infinite-length-parts/sum`). -/
inductive InfSumElem : Type
  | a | b (n : ℕ) | e | d (n : ℕ) (j : Fin (n + 1)) | g (n : ℕ) | h
  deriving DecidableEq
private def infSumLe : InfSumElem → InfSumElem → Prop
  | .a, _ => True
  | .b m, y => match y with | .a => False | .b n | .d n _ => m = n | .e | .g _ | .h => True
  | .e, .a | .e, .b _ | .e, .d _ _ => False | .e, _ => True
  | .d m i, y => match y with
    | .a | .b _ | .e => False | .d n j => m = n ∧ i.1 ≤ j.1 | .g n => m = n | .h => True
  | .g m, .g n => m = n | .g _, .h => True | .g _, _ => False | .h, .h => True | .h, _ => False
private def infSumSup : InfSumElem → InfSumElem → InfSumElem
  | .a, y => y | x, .a => x | .h, _ | _, .h => .h
  | .b m, .b n => if m = n then .b m else .e | .b _, .e | .e, .b _ | .e, .e => .e
  | .b m, .d n j | .d n j, .b m => if m = n then .d n j else .g n
  | .b _, .g n | .g n, .b _ | .e, .d n _ | .d n _, .e | .e, .g n | .g n, .e => .g n
  | .d m i, .d n j => if h : m = n then .d m ⟨max i.1 j.1, by omega⟩ else .h
  | .d m _, .g n | .g n, .d m _ | .g m, .g n => if m = n then .g n else .h
private def infSumInf : InfSumElem → InfSumElem → InfSumElem
  | .h, y => y | x, .h => x | .a, _ | _, .a => .a
  | .g m, .g n => if m = n then .g m else .e | .g _, .e | .e, .g _ | .e, .e => .e
  | .g m, .d n j | .d n j, .g m => if m = n then .d n j else .b n
  | .g _, .b n | .b n, .g _ | .e, .d n _ | .d n _, .e | .e, .b n | .b n, .e => .b n
  | .d m i, .d n j => if m = n then .d m ⟨min i.1 j.1, by omega⟩ else .a
  | .d m _, .b n | .b n, .d m _ | .b m, .b n => if m = n then .b n else .a
@[instance_reducible] private def instLatticeInfSumElem : Lattice InfSumElem where
  le := infSumLe; sup := infSumSup; inf := infSumInf
  le_refl x := by cases x <;> simp [infSumLe]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp [infSumLe] at hxy hyz ⊢ <;> omega
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp only [infSumLe] at hxy hyx <;>
      first | rfl | exact congrArg _ hxy |
        (rcases hxy with ⟨rfl, h1⟩; exact congrArg _ (Fin.ext (le_antisymm h1 hyx.2)))
  le_sup_left x y := by
    cases x <;> cases y <;> simp [infSumSup, infSumLe]; all_goals split_ifs with h <;> simp [h]
  le_sup_right x y := by
    cases x <;> cases y <;> simp [infSumSup, infSumLe]; all_goals split_ifs with h <;> simp [h]
  sup_le x y z hxz hyz := by
    cases x <;> cases y <;> simp [infSumSup] <;> try split_ifs
    all_goals cases z <;> simp [infSumLe] at hxz hyz ⊢ <;> omega
  inf_le_left x y := by
    cases x <;> cases y <;> simp [infSumInf, infSumLe]; all_goals split_ifs with h <;> simp [h]
  inf_le_right x y := by
    cases x <;> cases y <;> simp [infSumInf, infSumLe]; all_goals split_ifs with h <;> simp [h]
  le_inf x y z hxy hxz := by
    cases y <;> cases z <;> simp [infSumInf] <;> try split_ifs
    all_goals cases x <;> simp [infSumLe] at hxy hxz ⊢ <;> omega
private def figInfLo : ModularM ℕ → InfSumElem | .bot => .a | .atom n => .b n | .top => .e
private def figInfHi : ModularM ℕ → InfSumElem | .bot => .e | .atom n => .g n | .top => .h
private noncomputable def figInfiniteSystem : SGluedSystem (ModularM ℕ) InfSumElem :=
  let _ := instLatticeInfSumElem
  let hmono (f : ModularM ℕ → InfSumElem)
      (hend : ∀ i, f .bot ≤ f (.atom i) ∧ f (.atom i) ≤ f .top) : Monotone f := fun x y h ↦ by
    rw [ModularM.le_def] at h; rcases h with rfl | rfl | rfl
    · cases y <;> first | exact le_rfl | exact (hend _).1 | exact (hend 0).1.trans (hend 0).2
    · cases x <;> first | exact le_rfl | exact (hend _).2 | exact (hend 0).1.trans (hend 0).2
    · exact le_rfl
  iccGluedSystem figInfLo figInfHi (fun s ↦ by cases s <;> exact trivial)
    (hmono figInfLo fun _ ↦ ⟨trivial, trivial⟩) (hmono figInfHi fun _ ↦ ⟨trivial, trivial⟩)
    (fun x y _ ↦ by cases x <;> cases y <;> exact trivial)
    (fun x y ↦ by
      cases x <;> cases y <;>
        try simp [ModularM.bot_inf, ModularM.inf_bot, ModularM.top_inf, ModularM.inf_top]
      rename_i m n; by_cases hmn : m = n
      · subst hmn; simp
      · rw [ModularM.atom_inf_atom_of_ne hmn]
        exact (by simp [infSumInf, infSumLe, hmn] : infSumLe (infSumInf (.g m) (.g n)) .e))
    (fun x y ↦ by
      cases x <;> cases y <;>
        try simp [ModularM.bot_sup, ModularM.sup_bot, ModularM.top_sup, ModularM.sup_top]
      rename_i m n; by_cases hmn : m = n
      · subst hmn; simp
      · rw [ModularM.atom_sup_atom_of_ne hmn]
        exact (by simp [infSumSup, infSumLe, hmn] : infSumLe .e (infSumSup (.b m) (.b n))))
private lemma figInf_mem_iff (s : ModularM ℕ) (x : InfSumElem) :
    x ∈ figInfiniteSystem.carrier s ↔ infSumLe (figInfLo s) x ∧ infSumLe x (figInfHi s) :=
  @Set.mem_Icc _ instLatticeInfSumElem.toPreorder _ _ _
private noncomputable def figInfEndIso (s : ModularM ℕ) (toM : InfSumElem → ModularM ℕ)
    (ofM : ModularM ℕ → InfSumElem) (hof : ∀ m, ofM m ∈ figInfiniteSystem.carrier s)
    (hl : ∀ x, x ∈ figInfiniteSystem.carrier s → ofM (toM x) = x) (hr : ∀ m, toM (ofM m) = m)
    (hrel : ∀ x y, x ∈ figInfiniteSystem.carrier s → y ∈ figInfiniteSystem.carrier s →
      (toM x ≤ toM y ↔ infSumLe x y)) : figInfiniteSystem.carrier s ≃o ModularM ℕ where
  toFun p := toM p.1; invFun m := ⟨ofM m, hof m⟩
  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (hl x hx); right_inv := hr
  map_rel_iff' := fun {p q} ↦ hrel p.1 q.1 p.2 q.2

/-- **Translator's Note 1 (`fig:infinite-length-parts/sum`, p. 21)**: over $\mathcal{M}_\mathbb{N}$
of height $2$, gluing $L_0 \simeq \mathcal{M}_\mathbb{N}$, $L_1 \simeq \mathcal{M}_\mathbb{N}$, and
finite components $L_n$ ($n \in \mathbb{N}$) yields an $S$-glued sum with both `WellFoundedLT` and
`WellFoundedGT` yet chains of arbitrary finite length. -/
theorem fig_infinite_length_counterexample :
    ∃ sys : SGluedSystem (ModularM ℕ) InfSumElem,
      FiniteDimensionalOrder (ModularM ℕ) ∧ Order.krullDim (ModularM ℕ) = 2 ∧
      Nonempty (sys.carrier .bot ≃o ModularM ℕ) ∧ Nonempty (sys.carrier .top ≃o ModularM ℕ) ∧
      (∀ s : ModularM ℕ, FiniteDimensionalOrder (sys.carrier s)) ∧
      (∀ n : ℕ, Finite (sys.carrier (.atom n))) ∧
      (WellFoundedLT sys.Total ∧ WellFoundedGT sys.Total) ∧
      ¬ FiniteDimensionalOrder sys.Total ∧
      (∀ n : ℕ, ∃ c : LTSeries sys.Total, c.length = n + 3) := by
  let sys := figInfiniteSystem
  have hkrull_S : Order.krullDim (ModularM ℕ) = 2 := le_antisymm krullDim_modularM_le <| by
    let c : LTSeries (ModularM ℕ) := LTSeries.mk 2 ![.bot, .atom 0, .top] fun i j h ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd h (by decide) | exact ⟨by simp, by decide⟩
    convert Order.LTSeries.length_le_krullDim c; rfl
  have hfin_S : FiniteDimensionalOrder (ModularM ℕ) :=
    finiteDimensionalOrder_of_krullDim_le (k := 2) hkrull_S.le
  have hA : Nonempty (sys.carrier .bot ≃o ModularM ℕ) :=
    ⟨figInfEndIso .bot (fun | .a => .bot | .b n => .atom n | _ => .top)
      (fun | .bot => .a | .atom n => .b n | .top => .e) (fun | .bot | .atom _ | .top => by trivial)
      (fun x hx ↦ by cases x <;> simp [figInf_mem_iff, figInfLo, figInfHi, infSumLe] at hx ⊢)
      (fun | .bot | .atom _ | .top => rfl)
      (fun x y hx hy ↦ by cases x <;> cases y <;>
        simp [figInf_mem_iff, figInfLo, figInfHi, infSumLe, ModularM.le_def] at hx hy ⊢)⟩
  have hΩ : Nonempty (sys.carrier .top ≃o ModularM ℕ) :=
    ⟨figInfEndIso .top (fun | .e => .bot | .g n => .atom n | _ => .top)
      (fun | .bot => .e | .atom n => .g n | .top => .h) (fun | .bot | .atom _ | .top => by trivial)
      (fun x hx ↦ by cases x <;> simp [figInf_mem_iff, figInfLo, figInfHi, infSumLe] at hx ⊢)
      (fun | .bot | .atom _ | .top => rfl)
      (fun x y hx hy ↦ by cases x <;> cases y <;>
        simp [figInf_mem_iff, figInfLo, figInfHi, infSumLe, ModularM.le_def] at hx hy ⊢)⟩
  have hmid_fin : ∀ n : ℕ, Finite (sys.carrier (.atom n)) := fun n ↦
    ((Set.finite_range (InfSumElem.d n)).insert (.b n) |>.insert .e |>.insert (.g n)).subset
      (fun x hx ↦ by
        rw [figInf_mem_iff] at hx; dsimp only [figInfLo, figInfHi, infSumLe] at hx
        rcases x with _ | m | _ | ⟨m, j⟩ | m | _
        · exact hx.1.elim
        · obtain rfl : m = n := hx.1.symm; simp
        · simp
        · obtain rfl : m = n := hx.1.symm; simp
        · obtain rfl : m = n := hx.2; simp
        · exact hx.2.elim) |>.to_subtype
  have hfin : ∀ s : ModularM ℕ, FiniteDimensionalOrder (sys.carrier s) := fun
    | .bot => have _ : Nonempty (sys.carrier .bot) := ⟨⟨.a, trivial, trivial⟩⟩
      finiteDimensionalOrder_of_krullDim_le (k := 2)
        ((Order.krullDim_eq_of_orderIso hA.some).symm ▸ krullDim_modularM_le)
    | .atom n =>
      have _ := hmid_fin n; have _ : Nonempty (sys.carrier (.atom n)) := ⟨⟨.b n, rfl, trivial⟩⟩
      finiteDimensionalOrder_of_finite
    | .top => have _ : Nonempty (sys.carrier .top) := ⟨⟨.e, trivial, trivial⟩⟩
      finiteDimensionalOrder_of_krullDim_le (k := 2)
        ((Order.krullDim_eq_of_orderIso hΩ.some).symm ▸ krullDim_modularM_le)
  have hchains : ∀ n : ℕ, ∃ c : LTSeries sys.Total, c.length = n + 3 := fun n ↦ by
    let fib : ℕ → ModularM ℕ | 0 => .bot | _ + 1 => .atom n
    let val : ℕ → InfSumElem
      | 0 => .a | 1 => .b n | k + 2 => if hk : k ≤ n then .d n ⟨k, by omega⟩ else .g n
    have hval (k : ℕ) : val k ∈ sys.carrier (fib k) := by
      rcases k with _ | _ | k
      · exact ⟨trivial, trivial⟩
      · exact ⟨rfl, trivial⟩
      · dsimp only [val, fib]; split_ifs <;>
          exact (figInf_mem_iff _ _).mpr (by simp [figInfLo, figInfHi, infSumLe])
    have mk_lt {s x y} (hx : x ∈ sys.carrier s) (hy : y ∈ sys.carrier s)
        (hl : infSumLe x y) (hn : x ≠ y) : sys.mkTotal s hx < sys.mkTotal s hy :=
      lt_of_le_of_ne (sys.sumLe_of_fiberLe (by simpa using sys.fiberLe_of_subtype_le hx hy hl))
        fun heq ↦ hn (by simpa using congrArg Subtype.val heq)
    refine ⟨LTSeries.mk (n + 3) (fun k ↦ sys.mkTotal _ (hval k.1))
      (Fin.strictMono_iff_lt_succ.mpr fun ⟨i, hi⟩ ↦ ?_), rfl⟩
    rcases i with _ | i
    · have h1 : val 1 ∈ sys.carrier .bot := ⟨trivial, trivial⟩
      exact (mk_lt (hval 0) h1 trivial (by simp [val])).trans_eq (Subtype.ext (by simp))
    · refine mk_lt (hval (i + 1)) (hval (i + 2)) ?_ ?_ <;> (rcases i with _ | i <;>
        dsimp only [val] <;> split_ifs <;> simp [infSumLe, Fin.ext_iff]; omega)
  have hnot : ¬ FiniteDimensionalOrder sys.Total := fun h ↦ by
    obtain ⟨hb, ht⟩ := Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mp h
    let k := ((Order.krullDim sys.Total).unbot hb).toNat; obtain ⟨c, hc⟩ := hchains k
    have hk : (k : ℕ∞) = (Order.krullDim sys.Total).unbot hb :=
      ENat.natCast_toNat fun ht' ↦ ht (by rw [← WithBot.coe_unbot _ hb, ht']; rfl)
    have hc' : (↑(k + 3) : WithBot ℕ∞) ≤ Order.krullDim sys.Total :=
      hc ▸ Order.LTSeries.length_le_krullDim c
    rw [← WithBot.coe_unbot _ hb, ← hk] at hc'
    exact absurd (Nat.cast_le.mp (WithBot.coe_le_coe.mp hc')) (by omega)
  exact ⟨sys, hfin_S, hkrull_S, hA, hΩ, hfin, hmid_fin,
    ⟨sys.wellFoundedLT_total hfin, sys.wellFoundedGT_total hfin⟩, hnot, hchains⟩

/-- **Translator's Note 2 (`fig:overlap`, p. 22)**: over $S = \mathrm{Fin}\ 4$ ($0 < 1 < 2 < 3$),
gluing $L_0 = \{0,1\}$, $L_1 = \{0,1,2,3\}$, $L_2 = \{2,3\}$, $L_3 = \{2,3\}$ yields a system
with $0 < 1$ and $L_1 \not\subseteq L_0$ yet $0_0 = 0_1$, failing weak monotonicity at $1 \prec 2$
and strong monotonicity at $0 \prec 1$. -/
theorem fig_overlap_bot_eq_counterexample :
    ∃ sys : SGluedSystem (Fin 4) (Fin 4),
      (0 : Fin 4) < 1 ∧ ¬ sys.carrier 1 ⊆ sys.carrier 0 ∧ sys.botTotal 0 = sys.botTotal 1 ∧
      ((1 : Fin 4) ⋖ 2 ∧ sys.carrier 2 ⊆ sys.carrier 1 ∧ ¬ sys.IsWeaklyMonotone) ∧
      ((0 : Fin 4) ⋖ 1 ∧ sys.carrier 0 ⊆ sys.carrier 1 ∧ ¬ sys.IsStronglyMonotone) := by
  let lo : Fin 4 → Fin 4 := ![0, 0, 2, 2]; let hi : Fin 4 → Fin 4 := ![1, 3, 3, 3]
  let sys := iccGluedSystem lo hi (by decide)
    (fun _ _ h ↦ by decide +revert) (fun _ _ h ↦ by decide +revert)
    (fun x y h ↦ by
      have hlt := h.lt; have hno : ¬ ∃ c : Fin 4, x < c ∧ c < y := fun ⟨c, h1, h2⟩ ↦ h.2 h1 h2
      fin_cases x <;> fin_cases y <;> first | exact absurd hlt (by decide) |
        exact absurd ⟨1, by decide, by decide⟩ hno |
        exact absurd ⟨2, by decide, by decide⟩ hno | decide) (by decide) (by decide)
  have hmem : ∀ s x, x ∈ sys.carrier s ↔ lo s ≤ x ∧ x ≤ hi s := fun _ _ ↦ Set.mem_Icc
  have h01 : (0 : Fin 4) ⋖ 1 := ⟨by decide, fun c _ _ ↦ by fin_cases c <;> omega⟩
  have h12 : (1 : Fin 4) ⋖ 2 := ⟨by decide, fun c _ _ ↦ by fin_cases c <;> omega⟩
  have hsub21 : sys.carrier 2 ⊆ sys.carrier 1 := fun x hx ↦
    (hmem _ _).mpr ⟨le_trans (by decide) ((hmem _ _).mp hx).1, ((hmem _ _).mp hx).2⟩
  have hsub01 : sys.carrier 0 ⊆ sys.carrier 1 := fun x hx ↦
    (hmem _ _).mpr ⟨((hmem _ _).mp hx).1, ((hmem _ _).mp hx).2.trans (by decide)⟩
  have hbot : ∀ s : Fin 4, 0 ∈ sys.carrier s → (sys.botTotal s).1 = 0 := fun s h0 ↦ by
    rw [botTotal_coe]
    exact le_antisymm (Subtype.mk_le_mk.mp
      (sys.subtype_le_of_fiberLe (sys.fiberBot_fiberLe h0) (sys.fiberBot_mem s) h0)) (Fin.zero_le _)
  refine ⟨sys, by decide, fun h ↦ absurd ((hmem 0 2).mp (h ((hmem 1 2).mpr (by decide))))
      (by decide), Subtype.ext ((hbot 0 ((hmem 0 0).mpr (by decide))).trans
        (hbot 1 ((hmem 1 0).mpr (by decide))).symm),
    ⟨h12, hsub21, fun hm ↦ sys.isWeaklyMonotone_iff.mp hm h12 hsub21⟩,
    ⟨h01, hsub01, fun hm ↦ ((sys.isStronglyMonotone_iff.mp hm) h01).2 hsub01⟩⟩

/-- **Addendum 2.2 counterexample (Translator's Note 2)**: over $S = \mathrm{Bool}$
($\mathrm{false} \prec \mathrm{true}$), gluing $L_{\mathrm{false}} = \{0, 1\}$ and
$L_{\mathrm{true}} = \{0, 1, 2\}$ inside $\mathrm{Fin}\ 3$ gives a weakly monotone $S$-glued
system with $0_{\mathrm{false}} = 0_{\mathrm{true}}$, refuting injectivity of `botSupHom` under
weak monotonicity alone. -/
theorem addendum_2_2_botSupHom_counterexample :
    ∃ sys : SGluedSystem Bool (Fin 3),
      sys.IsWeaklyMonotone ∧ sys.botTotal false = sys.botTotal true ∧
      Nonempty (FiniteDimensionalOrder Bool) ∧
      (∀ s : Bool, Nonempty (@FiniteDimensionalOrder (sys.carrier s)
        (sys.instFiberLattice s).toPreorder)) ∧
      ∀ [FiniteDimensionalOrder Bool] (hfin : ∀ s : Bool,
          @FiniteDimensionalOrder (sys.carrier s) (sys.instFiberLattice s).toPreorder),
        ¬ Function.Injective (@SGluedSystem.botSupHom Bool _ (Fin 3) sys _ hfin) := by
  let lo : Bool → Fin 3 := fun | false => 0 | true => 0
  let hi : Bool → Fin 3 := fun | false => 1 | true => 2
  let sys := iccGluedSystem lo hi (fun s ↦ by cases s <;> decide)
    (fun x y h ↦ by cases x <;> cases y <;> first | exact absurd h (by decide) | decide)
    (fun x y h ↦ by cases x <;> cases y <;> first | exact absurd h (by decide) | decide)
    (fun x y h ↦ by
      have hlt := h.lt
      cases x <;> cases y <;> first | exact absurd hlt (by decide) | decide)
    (by decide) (by decide)
  have hmem : ∀ s x, x ∈ sys.carrier s ↔ lo s ≤ x ∧ x ≤ hi s := fun _ _ ↦ Set.mem_Icc
  have hweak : sys.IsWeaklyMonotone := by
    rw [sys.isWeaklyMonotone_iff]
    intro x y hxy
    cases x <;> cases y <;> try exact absurd hxy.lt (by decide)
    intro hsub
    exact absurd ((hmem false 2).mp (hsub ((hmem true 2).mpr (by decide)))).2 (by decide)
  have hbot : ∀ s : Bool, (sys.botTotal s).1 = 0 := fun s ↦ by
    rw [botTotal_coe]
    have h0 : (0 : Fin 3) ∈ sys.carrier s := (hmem s 0).mpr (by cases s <;> decide)
    exact le_antisymm (Subtype.mk_le_mk.mp
      (sys.subtype_le_of_fiberLe (sys.fiberBot_fiberLe h0) (sys.fiberBot_mem s) h0)) (Fin.zero_le _)
  have hbot_eq : sys.botTotal false = sys.botTotal true :=
    Subtype.ext ((hbot false).trans (hbot true).symm)
  refine ⟨sys, hweak, hbot_eq, ⟨finiteDimensionalOrder_of_finite⟩,
    fun s ↦ ⟨@finiteDimensionalOrder_of_finite _ (sys.instFiberLattice s).toPreorder
      ⟨⟨0, (hmem s 0).mpr (by cases s <;> decide)⟩⟩ Subtype.finite⟩,
    fun {_} hfin hinj ↦ ?_⟩
  have hfalse : (false : Bool) = true := hinj (by
    simpa [@SGluedSystem.botSupHom_apply Bool _ (Fin 3) sys _ hfin] using hbot_eq)
  exact Bool.noConfusion hfalse

end TranslatorsNoteFigures
end Papers.arxiv_2409_10738
