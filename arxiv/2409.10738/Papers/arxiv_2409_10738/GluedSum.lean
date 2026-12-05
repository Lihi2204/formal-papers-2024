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

public import Papers.arxiv_2409_10738.Defs

/-!
# Section 2 (Part I): $S$-Glued Sum Order, Duality, and Statements (10)–(14*)

Formalizes the first half of Section 2 of Christian Herrmann, *S-Glued sums of lattices*
(`arXiv:2409.10738`, translated by Dale R. Worley), together with Translator's Note 2's correction
to (12), using standard Lean axioms:

1. **$S$-glued sum carrier and order (`Total`, `SumLe`)**: transitive closure of fiber orders
   $\le_x$ on $L = \bigcup_{x \in S} L_x$, monotone-chain characterization (10), interval convexity
   (11), and partial order on `sys.Total`.
2. **Order duality (`SGluedSystem.dual`)**: the dual $S^{\mathrm{op}}$-glued system and transport
   maps `toDualTotal` / `ofDualTotal`.
3. **Extrema and local join/meet formulas (12)–(14*)**: comparison of $0_x, 1_x$ (with
   Translator's Note 2), $\sup_L(0_x, 0_y) = 0_{x \vee y}$, $\inf_L(1_x, 1_y) = 1_{x \wedge y}$, and
   local joins/meets $a \sqcup_x b = \sup_L(a, b)$, $a \sqcap_x b = \inf_L(a, b)$.

## Main declarations

- `Papers.«arxiv-2409.10738».SGluedSystem.Total`, `SumLe`, `instPartialOrderTotal`,
  `ofFiberOrderEmbedding`, `dual`, `toDualTotal`, `ofDualTotal`.
- `Papers.«arxiv-2409.10738».SGluedSystem.sumLe_iff_chain`, `mem_and_fiberLe_of_sumLe_of_sumLe`,
  `botTotal_lt_iff`, `topTotal_lt_iff`, `isLUB_botTotal`, `isGLB_topTotal`, `isLUB_of_mem`,
  `isGLB_of_mem`.

## Source correspondence

- `Herr1973a-en.v3.tex`, Section 2 (pp. 4–6), statements (10)–(14) and duals (12*)–(14*), and
  Translator's Note 2 (p. 22).
-/

public section

namespace Papers.arxiv_2409_10738

section GluedSumOrder

open scoped SGluedSystem

variable {S : Type*} [Lattice S] {α : Type*} (sys : SGluedSystem S α)

namespace SGluedSystem

/-- The carrier $L = \bigcup_{x \in S} L_x$ of the $S$-glued sum of `sys`. -/
abbrev Total : Type _ := sys.unionCarrier

/-- Construct an element of `sys.Total` from a witness `a ∈ sys.carrier x`. -/
def mkTotal (x : S) {a : α} (ha : a ∈ sys.carrier x) : sys.Total :=
  ⟨a, (sys.mem_unionCarrier).mpr ⟨x, ha⟩⟩

lemma mkTotal_def (x : S) {a : α} (ha : a ∈ sys.carrier x) :
    sys.mkTotal x ha = ⟨a, (sys.mem_unionCarrier).mpr ⟨x, ha⟩⟩ := by rfl

@[simp] lemma mkTotal_coe (x : S) {a : α} (ha : a ∈ sys.carrier x) :
    (sys.mkTotal x ha).1 = a := by rfl

/-- Extract a fiber index `x : S` with `a.1 ∈ sys.carrier x` from `a : sys.Total`. -/
lemma exists_mem_carrier (a : sys.Total) : ∃ x : S, a.1 ∈ sys.carrier x :=
  (sys.mem_unionCarrier).mp a.2

/-- Embed an element of the fiber $L_x$ into `sys.Total`. -/
def ofFiber (x : S) (a : sys.carrier x) : sys.Total := sys.mkTotal x a.2

lemma ofFiber_def (x : S) (a : sys.carrier x) : sys.ofFiber x a = sys.mkTotal x a.2 := by rfl
@[simp] lemma ofFiber_coe (x : S) (a : sys.carrier x) : (sys.ofFiber x a).1 = a.1 := by rfl
lemma ofFiber_mem (x : S) (a : sys.carrier x) :
    (sys.ofFiber x a).1 ∈ sys.carrier x := a.2

lemma ofFiber_injective (x : S) : Function.Injective (sys.ofFiber x) :=
  fun _ _ h ↦ Subtype.ext (by simpa using congrArg (fun z : sys.Total ↦ z.1) h)

/-- Smallest element $0_x$ of $L_x$ viewed in `sys.Total`. -/
def botTotal (x : S) : sys.Total := sys.mkTotal x (sys.fiberBot_mem x)

lemma botTotal_def (x : S) : sys.botTotal x = sys.mkTotal x (sys.fiberBot_mem x) := by rfl
@[simp] lemma botTotal_coe (x : S) : (sys.botTotal x).1 = sys.fiberBot x := by rfl

/-- Largest element $1_x$ of $L_x$ viewed in `sys.Total`. -/
def topTotal (x : S) : sys.Total := sys.mkTotal x (sys.fiberTop_mem x)

lemma topTotal_def (x : S) : sys.topTotal x = sys.mkTotal x (sys.fiberTop_mem x) := by rfl
@[simp] lemma topTotal_coe (x : S) : (sys.topTotal x).1 = sys.fiberTop x := by rfl

/-- Fiber join $a \sqcup_x b$ viewed in `sys.Total`. -/
def supTotal (x : S) {a b : sys.Total} (ha : a.1 ∈ sys.carrier x) (hb : b.1 ∈ sys.carrier x) :
    sys.Total :=
  sys.mkTotal x (sys.fiberSup_mem x ha hb)

lemma supTotal_def (x : S) {a b : sys.Total} (ha : a.1 ∈ sys.carrier x)
    (hb : b.1 ∈ sys.carrier x) : sys.supTotal x ha hb = sys.mkTotal x (sys.fiberSup_mem x ha hb) :=
  by rfl

@[simp] lemma supTotal_coe (x : S) {a b : sys.Total} (ha : a.1 ∈ sys.carrier x)
    (hb : b.1 ∈ sys.carrier x) : (sys.supTotal x ha hb).1 = sys.fiberSup x ha hb := by rfl

/-- Fiber meet $a \sqcap_x b$ viewed in `sys.Total`. -/
def infTotal (x : S) {a b : sys.Total} (ha : a.1 ∈ sys.carrier x) (hb : b.1 ∈ sys.carrier x) :
    sys.Total :=
  sys.mkTotal x (sys.fiberInf_mem x ha hb)

lemma infTotal_def (x : S) {a b : sys.Total} (ha : a.1 ∈ sys.carrier x)
    (hb : b.1 ∈ sys.carrier x) : sys.infTotal x ha hb = sys.mkTotal x (sys.fiberInf_mem x ha hb) :=
  by rfl

@[simp] lemma infTotal_coe (x : S) {a b : sys.Total} (ha : a.1 ∈ sys.carrier x)
    (hb : b.1 ∈ sys.carrier x) : (sys.infTotal x ha hb).1 = sys.fiberInf x ha hb := by rfl

/-- Single-fiber step relation: $a \le_x b$ for some $x \in S$. -/
def StepLe (a b : sys.Total) : Prop := ∃ x : S, sys.fiberLe x a.1 b.1

lemma stepLe_iff (a b : sys.Total) : sys.StepLe a b ↔ ∃ x : S, sys.fiberLe x a.1 b.1 := Iff.rfl

/-- The partial order $\le$ on `sys.Total`, the reflexive transitive closure of `StepLe`. -/
def SumLe (a b : sys.Total) : Prop := Relation.ReflTransGen sys.StepLe a b

lemma sumLe_iff (a b : sys.Total) :
    sys.SumLe a b ↔ Relation.ReflTransGen sys.StepLe a b := Iff.rfl

/-- Every fiber inequality $a \le_x b$ implies `sys.SumLe a b`. -/
lemma sumLe_of_fiberLe {x : S} {a b : sys.Total} (hab : sys.fiberLe x a.1 b.1) :
    sys.SumLe a b :=
  Relation.ReflTransGen.single ⟨x, hab⟩

/-- Reflexivity of `sys.SumLe`. -/
lemma sumLe_refl (a : sys.Total) : sys.SumLe a a :=
  Relation.ReflTransGen.refl

/-- Transitivity of `sys.SumLe`. -/
lemma sumLe_trans {a b c : sys.Total} (hab : sys.SumLe a b) (hbc : sys.SumLe b c) :
    sys.SumLe a c :=
  hab.trans hbc

private def increasingChainAux : ℕ → S → sys.Total → sys.Total → Prop
  | 0, x, a, b => sys.fiberLe x a.1 b.1
  | n + 1, x, a, c => ∃ (y : S) (b : sys.Total),
      x ≤ y ∧ sys.fiberLe x a.1 b.1 ∧ increasingChainAux n y b c

/-- Monotone chain witness for statement (10): a chain $a = a_0 \le_{x_1} a_1 \le_{x_2} \cdots
\le_{x_n} a_n = b$ with $x \le x_1 \le x_2 \le \cdots \le x_n$ in $S$. -/
def IncreasingChain (x : S) (a b : sys.Total) : Prop :=
  ∃ n : ℕ, increasingChainAux sys n x a b

private lemma increasingChain_single {x : S} {a b : sys.Total} (hab : sys.fiberLe x a.1 b.1) :
    sys.IncreasingChain x a b :=
  ⟨0, hab⟩

private lemma increasingChain_cons {x y : S} {a b c : sys.Total} (hxy : x ≤ y)
    (hab : sys.fiberLe x a.1 b.1) (hbc : sys.IncreasingChain y b c) :
    sys.IncreasingChain x a c :=
  let ⟨n, hn⟩ := hbc
  ⟨n + 1, y, b, hxy, hab, hn⟩

/-- Every `IncreasingChain` implies `sys.SumLe`. -/
lemma IncreasingChain.sumLe {x : S} {a b : sys.Total} (h : sys.IncreasingChain x a b) :
    sys.SumLe a b := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing x a with
  | zero => exact sys.sumLe_of_fiberLe hn
  | succ n ih =>
    obtain ⟨y, m, _, ham, hmb⟩ := hn
    exact sys.sumLe_trans (sys.sumLe_of_fiberLe ham) (ih hmb)

/-- The right endpoint of an `IncreasingChain` starting at `x` lies in `L_s` for some `s ≥ x`. -/
lemma IncreasingChain.exists_mem_right {x : S} {a b : sys.Total}
    (h : sys.IncreasingChain x a b) : ∃ s : S, x ≤ s ∧ b.1 ∈ sys.carrier s := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing x a with
  | zero => exact ⟨x, le_rfl, sys.fiberLe_mem_right hn⟩
  | succ n ih =>
    obtain ⟨y, m, hxy, _, hmb⟩ := hn
    obtain ⟨s, hys, hbs⟩ := ih hmb
    exact ⟨s, hxy.trans hys, hbs⟩

/-- Shifting the starting index of an `IncreasingChain` upward via statement (9) when the left
endpoint lies in $L_{x_0}$. -/
lemma increasingChain_sup_left {x₀ x : S} {a b : sys.Total}
    (h : sys.IncreasingChain x a b) (ha₀ : a.1 ∈ sys.carrier x₀) :
    sys.IncreasingChain (x₀ ⊔ x) a b := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  induction n generalizing x₀ x a with
  | zero =>
    have h' := sys.le_sup_of_mem hn ha₀
    rwa [sup_comm] at h'
  | succ n ih =>
    obtain ⟨y, m, hxy, ham, hmb⟩ := hn
    have ham' := sys.le_sup_of_mem ham ha₀
    rw [sup_comm] at ham'
    refine ⟨x₀ ⊔ y, m, sup_le_sup_left hxy x₀, ham', ?_⟩
    simpa [sup_assoc, sup_eq_right.mpr hxy] using ih (x₀ := x₀ ⊔ x) (sys.fiberLe_mem_right ham') hmb

/-- **Statement (10)**: In a finite-length lattice `S`, $a \le b$ holds in $L$ if and only if
there exists an increasing chain $a = a_0 \le_{x_1} a_1 \le_{x_2} \cdots \le_{x_n} a_n = b$ with
$x_1 \le x_2 \le \cdots \le x_n$ in $S$. -/
theorem sumLe_iff_chain {a b : sys.Total} :
    sys.SumLe a b ↔ ∃ x : S, sys.IncreasingChain x a b := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hc⟩ ↦ hc.sumLe⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨x, hbx⟩ := sys.exists_mem_carrier b
    exact ⟨x, sys.increasingChain_single (sys.fiberLe_refl hbx)⟩
  | @head u v hstep _ ih =>
    rcases hstep with ⟨x, hux⟩
    obtain ⟨y, hvy⟩ := ih
    have hvy' := sys.increasingChain_sup_left hvy (sys.fiberLe_mem_right hux)
    rw [sup_comm] at hvy'
    exact ⟨x, sys.increasingChain_cons le_sup_right hux hvy'⟩

/-- Second clause of **Statement (10)**: if $a \le b$ in $L$ and $a \in L_x$, then there is an
increasing chain starting at index $x_1 \ge x$. -/
theorem sumLe_iff_chain_of_mem {x : S} {a b : sys.Total}
    (hax : a.1 ∈ sys.carrier x) :
    sys.SumLe a b ↔ ∃ x₁ : S, x ≤ x₁ ∧ sys.IncreasingChain x₁ a b := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, hc⟩ ↦ hc.sumLe⟩
  obtain ⟨y, hy⟩ := sys.sumLe_iff_chain.mp h
  exact ⟨x ⊔ y, le_sup_left, sys.increasingChain_sup_left hy hax⟩

/-- Right-to-left chain membership: if `IncreasingChain r p q` with `x ≤ r` and `q.1 ∈ L_x`, then
`p.1 ∈ L_x` and `p.1 ≤_x q.1`. -/
private lemma increasingChain_mem_left_of_mem_right {x r : S} {p q : sys.Total}
    (hpq : sys.IncreasingChain r p q) (hxr : x ≤ r) (hqx : q.1 ∈ sys.carrier x) :
    p.1 ∈ sys.carrier x ∧ sys.fiberLe x p.1 q.1 := by
  obtain ⟨n, hn⟩ := hpq
  induction n generalizing x r p with
  | zero =>
    have hp_x : p.1 ∈ sys.carrier x := sys.glued_ideal_mem_of_le hxr hqx hn
    exact ⟨hp_x, (sys.fiberLe_iff_of_le hxr hp_x (sys.fiberLe_mem_left hn)
      hqx (sys.fiberLe_mem_right hn)).mpr hn⟩
  | succ n ih =>
    obtain ⟨t, m, hrt, hpm, hmq⟩ := hn
    obtain ⟨hm_x, hmq_x⟩ := ih (hxr.trans hrt) hqx hmq
    have hp_x : p.1 ∈ sys.carrier x := sys.glued_ideal_mem_of_le hxr hm_x hpm
    exact ⟨hp_x, sys.fiberLe_trans ((sys.fiberLe_iff_of_le hxr hp_x (sys.fiberLe_mem_left hpm)
      hm_x (sys.fiberLe_mem_right hpm)).mpr hpm) hmq_x⟩

/-- **Statement (11)** (order agreement): if $a \le b$ in $L$ and $a, b \in L_x$, then
$a \le_x b$. -/
theorem fiberLe_of_sumLe {x : S} {a b : sys.Total}
    (hab : sys.SumLe a b) (hax : a.1 ∈ sys.carrier x) (hbx : b.1 ∈ sys.carrier x) :
    sys.fiberLe x a.1 b.1 := by
  obtain ⟨x₁, hxx₁, hc⟩ := (sys.sumLe_iff_chain_of_mem hax).mp hab
  exact (sys.increasingChain_mem_left_of_mem_right hc hxx₁ hbx).2

/-- **Statement (11)** (interval convexity): if $a \le c \le b$ in $L$ and $a, b \in L_x$, then
$c \in L_x$ and $a \le_x c \le_x b$. -/
theorem mem_and_fiberLe_of_sumLe_of_sumLe {x : S} {a c b : sys.Total}
    (hac : sys.SumLe a c) (hcb : sys.SumLe c b)
    (hax : a.1 ∈ sys.carrier x) (hbx : b.1 ∈ sys.carrier x) :
    c.1 ∈ sys.carrier x ∧ sys.fiberLe x a.1 c.1 ∧ sys.fiberLe x c.1 b.1 := by
  obtain ⟨x₁, hxx₁, hc₁⟩ := (sys.sumLe_iff_chain_of_mem hax).mp hac
  obtain ⟨s, hx₁s, hcs⟩ := hc₁.exists_mem_right
  obtain ⟨y₁, hy₁⟩ := sys.sumLe_iff_chain.mp hcb
  obtain ⟨hcx, hcb_x⟩ := sys.increasingChain_mem_left_of_mem_right
    (sys.increasingChain_sup_left hy₁ hcs) ((hxx₁.trans hx₁s).trans le_sup_left) hbx
  exact ⟨hcx, sys.fiberLe_of_sumLe hac hax hcx, hcb_x⟩

/-- Scoped `PartialOrder` instance on `sys.Total` (`Theorem 2.1`). -/
scoped instance instPartialOrderTotal : PartialOrder sys.Total where
  le := sys.SumLe
  le_refl := sys.sumLe_refl
  le_trans _ _ _ := sys.sumLe_trans
  le_antisymm a b hab hba := by
    obtain ⟨x, hax⟩ := sys.exists_mem_carrier a
    have hbx : b.1 ∈ sys.carrier x :=
      (sys.mem_and_fiberLe_of_sumLe_of_sumLe hab hba hax hax).1
    exact Subtype.ext (sys.fiberLe_antisymm
      (sys.fiberLe_of_sumLe hab hax hbx) (sys.fiberLe_of_sumLe hba hbx hax))

/-- Equivalence between `≤` on `sys.Total` and `sys.SumLe`. -/
lemma total_le_iff_sumLe {a b : sys.Total} :
    a ≤ b ↔ sys.SumLe a b :=
  Iff.rfl

/-- Characterization of `a ≤ b` in `sys.Total` when both lie in `sys.carrier x`. -/
lemma le_total_iff_fiberLe {x : S} {a b : sys.Total}
    (hax : a.1 ∈ sys.carrier x) (hbx : b.1 ∈ sys.carrier x) :
    a ≤ b ↔ sys.fiberLe x a.1 b.1 :=
  ⟨fun h ↦ sys.fiberLe_of_sumLe h hax hbx, fun h ↦ sys.sumLe_of_fiberLe h⟩

/-- Canonical order embedding `sys.carrier x ↪o sys.Total` of each fiber into the $S$-glued sum. -/
def ofFiberOrderEmbedding (x : S) : sys.carrier x ↪o sys.Total where
  toFun := sys.ofFiber x
  inj' := sys.ofFiber_injective x
  map_rel_iff' {a b} :=
    ⟨fun h ↦ sys.subtype_le_of_fiberLe (sys.fiberLe_of_sumLe h a.2 b.2) a.2 b.2,
     fun h ↦ sys.sumLe_of_fiberLe (sys.fiberLe_of_subtype_le a.2 b.2 h)⟩

/-- Application equation for `ofFiberOrderEmbedding`. -/
@[simp]
lemma ofFiberOrderEmbedding_apply (x : S) (a : sys.carrier x) :
    sys.ofFiberOrderEmbedding x a = sys.ofFiber x a := by rfl

/-- Extracting the first strict step from an `IncreasingChain` between two distinct elements. -/
lemma exists_first_lt_of_increasingChain
    {x r : S} {a e : sys.Total} (hc : sys.IncreasingChain r a e) (hxr : x ≤ r)
    (hax : a.1 ∈ sys.carrier x) (hane : a ≠ e) :
    ∃ (x₁ : S) (a₁ : sys.Total), x ≤ x₁ ∧ sys.fiberLt x₁ a.1 a₁.1 ∧ a₁ ≤ e := by
  obtain ⟨n, hn⟩ := hc
  induction n generalizing x r a with
  | zero =>
    have hu_s := sys.fiberLe_mem_left hn
    have hv_s := sys.fiberLe_mem_right hn
    refine ⟨r, e, hxr, sys.fiberLt_of_subtype_lt hu_s hv_s
      (lt_of_le_of_ne (sys.subtype_le_of_fiberLe hn hu_s hv_s) fun heq ↦
        hane (Subtype.ext (congrArg (fun z : sys.carrier r ↦ z.1) heq))), le_rfl⟩
  | succ n ih =>
    obtain ⟨t, m, hrt, ham, hme⟩ := hn
    by_cases ham_eq : a = m
    · subst ham_eq
      exact ih (hxr.trans hrt) hax hane hme
    · have hu_s := sys.fiberLe_mem_left ham
      have hm_s := sys.fiberLe_mem_right ham
      refine ⟨r, m, hxr, sys.fiberLt_of_subtype_lt hu_s hm_s
        (lt_of_le_of_ne (sys.subtype_le_of_fiberLe ham hu_s hm_s) fun heq ↦
          ham_eq (Subtype.ext (congrArg (fun z : sys.carrier r ↦ z.1) heq))),
        IncreasingChain.sumLe (sys := sys) ⟨n, hme⟩⟩

/-! ### Order-Dual $S^{\mathrm{op}}$-Glued System -/

/-- The order-dual $S^{\mathrm{op}}$-glued system obtained by replacing each fiber $L_x$ with its
order dual $L_x^{\mathrm{op}}$. -/
def dual : SGluedSystem Sᵒᵈ α where
  carrier x := sys.carrier (OrderDual.ofDual x)
  instLattice x := @OrderDual.instLattice (sys.carrier (OrderDual.ofDual x))
    (sys.instLattice (OrderDual.ofDual x))
  instBoundedOrder x :=
    @OrderDual.instBoundedOrder (sys.carrier (OrderDual.ofDual x))
      (@Preorder.toLE _ (@PartialOrder.toPreorder _
        (@SemilatticeInf.toPartialOrder _
          (@Lattice.toSemilatticeInf _ (sys.instLattice (OrderDual.ofDual x))))))
      (sys.instBoundedOrder (OrderDual.ofDual x))
  glued_filter_ideal x y hxy hne := by
    let _ := sys.instFiberLattice (OrderDual.ofDual x)
    let _ := sys.instFiberLattice (OrderDual.ofDual y)
    obtain ⟨w, hwx, hwy⟩ := hne
    have hxy' : OrderDual.ofDual y ≤ OrderDual.ofDual x := hxy
    refine ⟨Order.isPFilter_of_forall_inf (L := (sys.carrier (OrderDual.ofDual x))ᵒᵈ)
        ⟨OrderDual.toDual ⟨w, hwx⟩, hwy⟩
        (fun a b ha hab ↦ sys.glued_ideal_mem_of_le hxy' ha
          (sys.fiberLe_of_subtype_le (OrderDual.ofDual b).2 (OrderDual.ofDual a).2 hab))
        (fun a b ha hb ↦ by
          have hmem : (a ⊓ b).1 = sys.fiberSup (OrderDual.ofDual x)
              (OrderDual.ofDual a).2 (OrderDual.ofDual b).2 := by
            rw [sys.fiberSup_def]; rfl
          change (a ⊓ b).1 ∈ sys.carrier (OrderDual.ofDual y)
          rw [hmem]
          exact sys.glued_ideal_sup_mem hxy' ha (OrderDual.ofDual a).2 hb (OrderDual.ofDual b).2),
      Order.isIdeal_of_forall_sup (L := (sys.carrier (OrderDual.ofDual y))ᵒᵈ)
        ⟨OrderDual.toDual ⟨w, hwy⟩, hwx⟩
        (fun a b hab hb ↦ sys.glued_filter_mem_of_le hxy' hb
          (sys.fiberLe_of_subtype_le (OrderDual.ofDual b).2 (OrderDual.ofDual a).2 hab))
        (fun a b ha hb ↦ by
          have hmem : (a ⊔ b).1 = sys.fiberInf (OrderDual.ofDual y)
              (OrderDual.ofDual a).2 (OrderDual.ofDual b).2 := by
            rw [sys.fiberInf_def]; rfl
          change (a ⊔ b).1 ∈ sys.carrier (OrderDual.ofDual x)
          rw [hmem]
          exact sys.glued_filter_inf_mem hxy' (OrderDual.ofDual a).2 ha
            (OrderDual.ofDual b).2 hb)⟩
  glued_order_compat x y hxy a b hax hay hbx hby :=
    (sys.glued_order_compat (OrderDual.ofDual y) (OrderDual.ofDual x) hxy b a
      hby hbx hay hax).symm
  glued_covBy_nonempty x y hxy := by
    obtain ⟨w, hwy, hwx⟩ := sys.glued_covBy_nonempty (OrderDual.ofDual y) (OrderDual.ofDual x)
      (toDual_covBy_toDual_iff.mp hxy)
    exact ⟨w, hwx, hwy⟩
  glued_inter_subset x y _ ha := by
    have ha' := sys.glued_inter_subset (OrderDual.ofDual x) (OrderDual.ofDual y) ha
    exact ⟨ha'.2, ha'.1⟩

@[simp]
lemma dual_carrier (s : Sᵒᵈ) : sys.dual.carrier s = sys.carrier (OrderDual.ofDual s) := by rfl

@[simp]
lemma dual_fiberBot (s : Sᵒᵈ) : sys.dual.fiberBot s = sys.fiberTop (OrderDual.ofDual s) := by
  rw [fiberBot_def, fiberTop_def]; rfl

@[simp]
lemma dual_fiberTop (s : Sᵒᵈ) : sys.dual.fiberTop s = sys.fiberBot (OrderDual.ofDual s) := by
  rw [fiberTop_def, fiberBot_def]; rfl

lemma dual_fiberLe_iff (s : Sᵒᵈ) {a b : α} :
    sys.dual.fiberLe s a b ↔ sys.fiberLe (OrderDual.ofDual s) b a := by
  rw [fiberLe_def, fiberLe_def]
  exact ⟨fun ⟨ha, hb, h⟩ ↦ ⟨hb, ha, h⟩, fun ⟨hb, ha, h⟩ ↦ ⟨ha, hb, h⟩⟩

/-- Transport an element of `sys.Total` to `sys.dual.Total`. -/
noncomputable def toDualTotal (a : sys.Total) : sys.dual.Total :=
  have hx := sys.exists_mem_carrier a
  ⟨a.1, (sys.dual.mem_unionCarrier).mpr ⟨OrderDual.toDual hx.choose, hx.choose_spec⟩⟩

/-- Transport an element of `sys.dual.Total` back to `sys.Total`. -/
noncomputable def ofDualTotal (a : sys.dual.Total) : sys.Total :=
  have hx := sys.dual.exists_mem_carrier a
  ⟨a.1, (sys.mem_unionCarrier).mpr ⟨OrderDual.ofDual hx.choose, hx.choose_spec⟩⟩

@[simp] lemma toDualTotal_coe (a : sys.Total) : (sys.toDualTotal a).1 = a.1 := by rfl
@[simp] lemma ofDualTotal_coe (a : sys.dual.Total) : (sys.ofDualTotal a).1 = a.1 := by rfl

@[simp]
lemma ofDualTotal_toDualTotal (a : sys.Total) : sys.ofDualTotal (sys.toDualTotal a) = a :=
  Subtype.ext (by simp)

@[simp]
lemma toDualTotal_ofDualTotal (a : sys.dual.Total) : sys.toDualTotal (sys.ofDualTotal a) = a :=
  Subtype.ext (by simp)

@[simp]
lemma toDualTotal_botTotal (x : S) :
    sys.toDualTotal (sys.botTotal x) = sys.dual.topTotal (OrderDual.toDual x) :=
  Subtype.ext (by simp)

@[simp]
lemma toDualTotal_topTotal (x : S) :
    sys.toDualTotal (sys.topTotal x) = sys.dual.botTotal (OrderDual.toDual x) :=
  Subtype.ext (by simp)

@[simp]
lemma toDualTotal_infTotal (x : S) {a b : sys.Total}
    (hax : a.1 ∈ sys.carrier x) (hbx : b.1 ∈ sys.carrier x) :
    sys.toDualTotal (sys.infTotal x hax hbx) =
      sys.dual.supTotal (OrderDual.toDual x) (a := sys.toDualTotal a)
        (b := sys.toDualTotal b) (by simpa using hax) (by simpa using hbx) := by
  apply Subtype.ext
  rw [toDualTotal_coe, infTotal_coe, supTotal_coe, fiberInf_def, fiberSup_def]; rfl

/-- `sys.dual.SumLe` on `toDualTotal` holds iff `sys.SumLe` holds in the reverse direction. -/
lemma dual_sumLe_iff {a b : sys.Total} :
    sys.dual.SumLe (sys.toDualTotal a) (sys.toDualTotal b) ↔ sys.SumLe b a := by
  have hL : ∀ {u v : sys.dual.Total}, sys.dual.SumLe u v →
      sys.SumLe (sys.ofDualTotal v) (sys.ofDualTotal u) := by
    intro u v h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact sys.sumLe_refl _
    | @head _ _ hstep _ ih =>
      rcases hstep with ⟨x, hpq⟩
      exact ih.trans (sys.sumLe_of_fiberLe ((sys.dual_fiberLe_iff x).mp hpq))
  have hR : ∀ {u v : sys.Total}, sys.SumLe u v →
      sys.dual.SumLe (sys.toDualTotal v) (sys.toDualTotal u) := by
    intro u v h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact sys.dual.sumLe_refl _
    | @head _ _ hstep _ ih =>
      rcases hstep with ⟨x, hpq⟩
      exact ih.trans (sys.dual.sumLe_of_fiberLe
        ((sys.dual_fiberLe_iff (OrderDual.toDual x)).mpr hpq))
  exact ⟨fun h ↦ by simpa using hL h, fun h ↦ hR h⟩

/-- The order dual of a `FiniteDimensionalOrder` is also finite-dimensional. -/
lemma finiteDimensionalOrder_orderDual (P : Type*) [Preorder P] [FiniteDimensionalOrder P] :
    FiniteDimensionalOrder Pᵒᵈ := by
  rw [Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top, Order.krullDim_orderDual]
  exact Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mp ‹FiniteDimensionalOrder P›

/-- Finite-length fibers transfer to `sys.dual`. -/
lemma dual_finiteDimensionalOrder
    (hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s)) (s : Sᵒᵈ) :
    FiniteDimensionalOrder (sys.dual.carrier s) := by
  let _ := sys.instFiberLattice (OrderDual.ofDual s)
  let _ := sys.dual.instFiberLattice s
  let e : sys.dual.carrier s ≃o (sys.carrier (OrderDual.ofDual s))ᵒᵈ :=
    { toFun := fun x ↦ OrderDual.toDual ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨(OrderDual.ofDual x).1, (OrderDual.ofDual x).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have h1 := hfin (OrderDual.ofDual s)
  rw [Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top, Order.krullDim_eq_of_orderIso e,
    Order.krullDim_orderDual]
  exact Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.mp h1

/-! ### Statements (12), (12*), (13), (13*), (14), and (14*) -/

/-- **Statement (12)** (monotonicity): in a finite-length lattice `S`, if $x \le y$, then
$0_x \le 0_y$ in $L$. -/
theorem botTotal_mono [FiniteDimensionalOrder S] : Monotone sys.botTotal := by
  intro x y hxy
  refine covBy_induction_right (P := fun z ↦ sys.botTotal x ≤ sys.botTotal z) le_rfl
    (fun u v _ huv _ ih ↦ ?_) hxy
  obtain ⟨w, hwu, hwv⟩ := sys.glued_covBy_nonempty u v huv
  obtain ⟨⟨h0v_u, _⟩, _, _, _⟩ := sys.inter_eq_Icc huv.le ⟨w, hwu, hwv⟩
  exact ih.trans (sys.sumLe_of_fiberLe (sys.fiberBot_fiberLe h0v_u))

/-- **Statement (12*)** (monotonicity): in a finite-length lattice `S`, if $x \le y$, then
$1_x \le 1_y$ in $L$. -/
theorem topTotal_mono [FiniteDimensionalOrder S] : Monotone sys.topTotal := by
  intro x y hxy
  refine covBy_induction_right (P := fun z ↦ sys.topTotal x ≤ sys.topTotal z) le_rfl
    (fun u v _ huv _ ih ↦ ?_) hxy
  obtain ⟨w, hwu, hwv⟩ := sys.glued_covBy_nonempty u v huv
  obtain ⟨_, ⟨_, h1u_v⟩, _, _⟩ := sys.inter_eq_Icc huv.le ⟨w, hwu, hwv⟩
  exact ih.trans (sys.sumLe_of_fiberLe (sys.fiberLe_fiberTop h1u_v))

private lemma botTotal_lt_of_covBy [FiniteDimensionalOrder S] {x y : S} (hxy : x ⋖ y) :
    sys.botTotal x < sys.botTotal y ↔ ¬ sys.carrier x ⊆ sys.carrier y := by
  have hle : sys.botTotal x ≤ sys.botTotal y := sys.botTotal_mono hxy.le
  obtain ⟨w, hwx, hwy⟩ := sys.glued_covBy_nonempty x y hxy
  obtain ⟨⟨h0y_x, _⟩, _, hIcc, _⟩ := sys.inter_eq_Icc hxy.le ⟨w, hwx, hwy⟩
  refine ⟨fun hlt hsub ↦ ?_, fun hnsub ↦ lt_of_le_of_ne hle fun heq ↦ hnsub ?_⟩
  · have h0x_Icc : sys.fiberBot x ∈ {a | sys.fiberLe x (sys.fiberBot y) a ∧
        sys.fiberLe x a (sys.fiberTop x)} := by
      rw [← hIcc]; exact ⟨sys.fiberBot_mem x, hsub (sys.fiberBot_mem x)⟩
    exact hlt.ne (Subtype.ext (sys.fiberLe_antisymm h0x_Icc.1 (sys.fiberBot_fiberLe h0y_x)).symm)
  · intro a hax
    have h0_eq : sys.fiberBot y = sys.fiberBot x := (congrArg Subtype.val heq).symm
    have ha_Icc : a ∈ {b | sys.fiberLe x (sys.fiberBot y) b ∧ sys.fiberLe x b (sys.fiberTop x)} :=
      ⟨h0_eq ▸ sys.fiberBot_fiberLe hax, sys.fiberLe_fiberTop hax⟩
    rw [← hIcc] at ha_Icc; exact ha_Icc.2

/-- **Statement (12)** (strict inequality, with Translator's Note 2 correction): for $x \le y$ in
a finite-length lattice `S`, $0_x < 0_y$ in $L$ if and only if $x < y$ and $L_x \not\subseteq L_y$.
-/
theorem botTotal_lt_iff [FiniteDimensionalOrder S] {x y : S} (hxy : x ≤ y) :
    sys.botTotal x < sys.botTotal y ↔ x < y ∧ ¬ sys.carrier x ⊆ sys.carrier y := by
  refine ⟨fun hlt ↦ ⟨lt_of_le_of_ne hxy fun h ↦ by subst h; exact lt_irrefl _ hlt,
    fun hsub ↦ not_le_of_gt hlt (sys.sumLe_of_fiberLe
      (sys.fiberBot_fiberLe (hsub (sys.fiberBot_mem x))))⟩, fun ⟨_, hnsub⟩ ↦ ?_⟩
  have hP : sys.botTotal x < sys.botTotal y ∨ sys.carrier x ⊆ sys.carrier y := by
    refine covBy_induction_right
      (P := fun u ↦ sys.botTotal x < sys.botTotal u ∨ sys.carrier x ⊆ sys.carrier u)
      (Or.inr Set.Subset.rfl) (fun u v hxu huv _ ih ↦ ?_) hxy
    rcases ih with hlt_u | hsub_u
    · exact Or.inl (lt_of_lt_of_le hlt_u (sys.botTotal_mono huv.le))
    · by_cases huv_sub : sys.carrier u ⊆ sys.carrier v
      · exact Or.inr (hsub_u.trans huv_sub)
      · exact Or.inl (lt_of_le_of_lt (sys.botTotal_mono hxu)
          ((sys.botTotal_lt_of_covBy huv).mpr huv_sub))
  exact hP.resolve_right hnsub

private lemma topTotal_lt_of_covBy [FiniteDimensionalOrder S] {x y : S} (hxy : x ⋖ y) :
    sys.topTotal x < sys.topTotal y ↔ ¬ sys.carrier y ⊆ sys.carrier x := by
  have hle : sys.topTotal x ≤ sys.topTotal y := sys.topTotal_mono hxy.le
  obtain ⟨w, hwx, hwy⟩ := sys.glued_covBy_nonempty x y hxy
  obtain ⟨_, ⟨_, h1x_y⟩, _, hIcc⟩ := sys.inter_eq_Icc hxy.le ⟨w, hwx, hwy⟩
  refine ⟨fun hlt hsub ↦ ?_, fun hnsub ↦ lt_of_le_of_ne hle fun heq ↦ hnsub ?_⟩
  · have h1y_Icc : sys.fiberTop y ∈ {a | sys.fiberLe y (sys.fiberBot y) a ∧
        sys.fiberLe y a (sys.fiberTop x)} := by
      rw [← hIcc]; exact ⟨hsub (sys.fiberTop_mem y), sys.fiberTop_mem y⟩
    exact hlt.ne (Subtype.ext (sys.fiberLe_antisymm h1y_Icc.2 (sys.fiberLe_fiberTop h1x_y)).symm)
  · intro a hay
    have h1_eq : sys.fiberTop x = sys.fiberTop y := congrArg Subtype.val heq
    have ha_Icc : a ∈ {b | sys.fiberLe y (sys.fiberBot y) b ∧ sys.fiberLe y b (sys.fiberTop x)} :=
      ⟨sys.fiberBot_fiberLe hay, h1_eq ▸ sys.fiberLe_fiberTop hay⟩
    rw [← hIcc] at ha_Icc; exact ha_Icc.1

/-- **Statement (12*)** (strict inequality, Translator's Note 2): for $x \le y$ in a
finite-length lattice `S`, $1_x < 1_y$ in $L$ if and only if $x < y$ and $L_y \not\subseteq L_x$. -/
theorem topTotal_lt_iff [FiniteDimensionalOrder S] {x y : S} (hxy : x ≤ y) :
    sys.topTotal x < sys.topTotal y ↔ x < y ∧ ¬ sys.carrier y ⊆ sys.carrier x := by
  refine ⟨fun hlt ↦ ⟨lt_of_le_of_ne hxy fun h ↦ by subst h; exact lt_irrefl _ hlt,
    fun hsub ↦ not_le_of_gt hlt (sys.sumLe_of_fiberLe
      (sys.fiberLe_fiberTop (hsub (sys.fiberTop_mem y))))⟩, fun ⟨_, hnsub⟩ ↦ ?_⟩
  have hP : sys.topTotal x < sys.topTotal y ∨ sys.carrier y ⊆ sys.carrier x := by
    refine covBy_induction_right
      (P := fun u ↦ sys.topTotal x < sys.topTotal u ∨ sys.carrier u ⊆ sys.carrier x)
      (Or.inr Set.Subset.rfl) (fun u v hxu huv _ ih ↦ ?_) hxy
    rcases ih with hlt_u | hsub_u
    · exact Or.inl (lt_of_lt_of_le hlt_u (sys.topTotal_mono huv.le))
    · by_cases hvu_sub : sys.carrier v ⊆ sys.carrier u
      · exact Or.inr (hvu_sub.trans hsub_u)
      · exact Or.inl (lt_of_le_of_lt (sys.topTotal_mono hxu)
          ((sys.topTotal_lt_of_covBy huv).mpr hvu_sub))
  exact hP.resolve_right hnsub

/-- **Statement (13)**: In a finite-length lattice `S`, $\sup_L(0_x, 0_y) = 0_{x \vee y}$ for
all $x, y \in S$. -/
theorem isLUB_botTotal [FiniteDimensionalOrder S] (x y : S) :
    IsLUB {sys.botTotal x, sys.botTotal y} (sys.botTotal (x ⊔ y)) := by
  refine ⟨?_, ?_⟩
  · rintro z (rfl | rfl)
    · exact sys.botTotal_mono le_sup_left
    · exact sys.botTotal_mono le_sup_right
  · intro e he
    obtain ⟨x₁, hxx₁, hc₁⟩ :=
      (sys.sumLe_iff_chain_of_mem (sys.fiberBot_mem x)).mp (he (Set.mem_insert _ _))
    obtain ⟨y₁, hyy₁, hc₂⟩ := (sys.sumLe_iff_chain_of_mem (sys.fiberBot_mem y)).mp
      (he (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    obtain ⟨xn, hx₁xn, hexn⟩ := hc₁.exists_mem_right
    obtain ⟨ym, hy₁ym, heym⟩ := hc₂.exists_mem_right
    have he_sup : e.1 ∈ sys.carrier (xn ⊔ ym) :=
      (sys.glued_inter_subset xn ym ⟨hexn, heym⟩).2
    have hxy_le : x ⊔ y ≤ xn ⊔ ym :=
      sup_le ((hxx₁.trans hx₁xn).trans le_sup_left) ((hyy₁.trans hy₁ym).trans le_sup_right)
    exact (sys.botTotal_mono hxy_le).trans (sys.sumLe_of_fiberLe (sys.fiberBot_fiberLe he_sup))

/-- **Statement (13*)**: In a finite-length lattice `S`, $\inf_L(1_x, 1_y) = 1_{x \wedge y}$ for
all $x, y \in S$. -/
theorem isGLB_topTotal [FiniteDimensionalOrder S] (x y : S) :
    IsGLB {sys.topTotal x, sys.topTotal y} (sys.topTotal (x ⊓ y)) := by
  have hS_od : FiniteDimensionalOrder Sᵒᵈ := finiteDimensionalOrder_orderDual S
  obtain ⟨_, hlub⟩ := sys.dual.isLUB_botTotal (OrderDual.toDual x) (OrderDual.toDual y)
  refine ⟨?_, ?_⟩
  · rintro z (rfl | rfl)
    · exact sys.topTotal_mono inf_le_left
    · exact sys.topTotal_mono inf_le_right
  · intro e he
    have he_ub : sys.toDualTotal e ∈
        upperBounds {sys.dual.botTotal (OrderDual.toDual x),
          sys.dual.botTotal (OrderDual.toDual y)} := by
      rintro z (hz | hz)
      · rw [hz, ← sys.toDualTotal_topTotal x]
        exact (sys.dual.total_le_iff_sumLe).mpr
          ((sys.dual_sumLe_iff).mpr ((sys.total_le_iff_sumLe).mp (he (Set.mem_insert _ _))))
      · rw [hz, ← sys.toDualTotal_topTotal y]
        exact (sys.dual.total_le_iff_sumLe).mpr ((sys.dual_sumLe_iff).mpr
          ((sys.total_le_iff_sumLe).mp (he (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    exact (sys.dual_sumLe_iff).mp (by
      simpa using (sys.dual.total_le_iff_sumLe).mp (hlub he_ub))

/-- **Statement (14)**: If $a, b \in L_x$, then $a \sqcup_x b$ is the least upper bound of
$\{a, b\}$ in $L$. -/
theorem isLUB_of_mem [FiniteDimensionalOrder S]
    (hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s))
    (x : S) {a b : sys.Total} (hax : a.1 ∈ sys.carrier x) (hbx : b.1 ∈ sys.carrier x) :
    IsLUB {a, b} (sys.supTotal x hax hbx) := by
  have hwfS : WellFounded (· > · : S → S → Prop) := wellFoundedGT_of_finiteDimensionalOrder S
  induction x using hwfS.induction generalizing a b with
  | h x ihS =>
    let R := Prod.Lex (· > · : sys.carrier x → sys.carrier x → Prop)
      (· > · : sys.carrier x → sys.carrier x → Prop)
    have hwfP : WellFounded R :=
      WellFounded.prod_lex (wellFoundedGT_of_finiteDimensionalOrder (sys.carrier x))
        (wellFoundedGT_of_finiteDimensionalOrder (sys.carrier x))
    suffices hpair : ∀ (p : sys.carrier x × sys.carrier x),
        IsLUB {sys.ofFiber x p.1, sys.ofFiber x p.2}
          (sys.supTotal x (sys.ofFiber_mem x p.1) (sys.ofFiber_mem x p.2)) from
      hpair (⟨a.1, hax⟩, ⟨b.1, hbx⟩)
    intro p
    induction p using hwfP.induction with
    | h p ihP =>
      rcases p with ⟨a', b'⟩
      have sup_mono : ∀ {u₁ u₂ v₁ v₂ : sys.carrier x}, u₁ ≤ u₂ → v₁ ≤ v₂ →
          sys.supTotal x (sys.ofFiber_mem x u₁) (sys.ofFiber_mem x v₁) ≤
            sys.supTotal x (sys.ofFiber_mem x u₂) (sys.ofFiber_mem x v₂) := by
        intro u₁ u₂ v₁ v₂ hu hv
        apply sys.sumLe_of_fiberLe (x := x)
        rw [supTotal_coe, supTotal_coe]
        exact sys.fiberSup_fiberLe (sys.ofFiber_mem x u₁) (sys.ofFiber_mem x v₁)
          (sys.fiberLe_trans (sys.fiberLe_of_subtype_le (sys.ofFiber_mem x u₁)
            (sys.ofFiber_mem x u₂) hu) (sys.fiberLe_fiberSup_left x _ _))
          (sys.fiberLe_trans (sys.fiberLe_of_subtype_le (sys.ofFiber_mem x v₁)
            (sys.ofFiber_mem x v₂) hv) (sys.fiberLe_fiberSup_right x _ _))
      refine ⟨?_, ?_⟩
      · rintro z (rfl | rfl)
        · exact sys.sumLe_of_fiberLe (sys.fiberLe_fiberSup_left x _ _)
        · exact sys.sumLe_of_fiberLe (sys.fiberLe_fiberSup_right x _ _)
      · intro e he
        have hae : sys.ofFiber x a' ≤ e := he (Set.mem_insert _ _)
        have hbe : sys.ofFiber x b' ≤ e := he (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        by_cases ha_eq : sys.ofFiber x a' = e
        · rw [← ha_eq] at hbe ⊢
          exact sys.sumLe_of_fiberLe (sys.fiberSup_fiberLe (sys.ofFiber_mem x a')
            (sys.ofFiber_mem x b') (sys.fiberLe_refl (sys.ofFiber_mem x a'))
            (sys.fiberLe_of_sumLe hbe (sys.ofFiber_mem x b') (sys.ofFiber_mem x a')))
        · by_cases hb_eq : sys.ofFiber x b' = e
          · rw [← hb_eq] at hae ⊢
            exact sys.sumLe_of_fiberLe (sys.fiberSup_fiberLe (sys.ofFiber_mem x a')
              (sys.ofFiber_mem x b')
              (sys.fiberLe_of_sumLe hae (sys.ofFiber_mem x a') (sys.ofFiber_mem x b'))
              (sys.fiberLe_refl (sys.ofFiber_mem x b')))
          · obtain ⟨r₁, hxr₁, hc₁⟩ := (sys.sumLe_iff_chain_of_mem a'.2).mp hae
            obtain ⟨r₂, hxr₂, hc₂⟩ := (sys.sumLe_iff_chain_of_mem b'.2).mp hbe
            obtain ⟨x₁, a₁, hxx₁, ha₁_lt, ha₁e⟩ :=
              sys.exists_first_lt_of_increasingChain hc₁ hxr₁ a'.2 ha_eq
            obtain ⟨y₁, b₁, hxy₁, hb₁_lt, hb₁e⟩ :=
              sys.exists_first_lt_of_increasingChain hc₂ hxr₂ b'.2 hb_eq
            by_cases hx₁_eq : x₁ = x
            · have ha₁x : a₁.1 ∈ sys.carrier x := hx₁_eq ▸ sys.fiberLt_mem_right ha₁_lt
              have ha₁_strict : a' < ⟨a₁.1, ha₁x⟩ :=
                sys.subtype_lt_of_fiberLt (hx₁_eq ▸ ha₁_lt) a'.2 ha₁x
              exact (sup_mono ha₁_strict.le le_rfl).trans ((ihP _ (Prod.Lex.left _ _
                ha₁_strict)).2 fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)
            · by_cases hy₁_eq : y₁ = x
              · have hb₁x : b₁.1 ∈ sys.carrier x := hy₁_eq ▸ sys.fiberLt_mem_right hb₁_lt
                have hb₁_strict : b' < ⟨b₁.1, hb₁x⟩ :=
                  sys.subtype_lt_of_fiberLt (hy₁_eq ▸ hb₁_lt) b'.2 hb₁x
                exact (sup_mono le_rfl hb₁_strict.le).trans ((ihP _ (Prod.Lex.right _
                  hb₁_strict)).2 fun z hz ↦ by rcases hz with rfl | rfl <;> assumption)
              · have hx_lt_x₁ : x < x₁ := lt_of_le_of_ne hxx₁ (Ne.symm hx₁_eq)
                have hx_lt_y₁ : x < y₁ := lt_of_le_of_ne hxy₁ (Ne.symm hy₁_eq)
                have ha_x₁ := sys.fiberLt_mem_left ha₁_lt
                have ha₁_x₁ := sys.fiberLt_mem_right ha₁_lt
                have hb_y₁ := sys.fiberLt_mem_left hb₁_lt
                have hb₁_y₁ := sys.fiberLt_mem_right hb₁_lt
                have ha_inf : (sys.ofFiber x a').1 ∈ sys.carrier (x₁ ⊓ y₁) :=
                  sys.inter_subset_of_le_of_le (le_inf hxx₁ hxy₁) inf_le_left ⟨a'.2, ha_x₁⟩
                have hb_inf : (sys.ofFiber x b').1 ∈ sys.carrier (x₁ ⊓ y₁) :=
                  sys.inter_subset_of_le_of_le (le_inf hxx₁ hxy₁) inf_le_right ⟨b'.2, hb_y₁⟩
                by_cases hinf_gt : x < x₁ ⊓ y₁
                · have hop_eq := ((sys.inter_isInterval_and_ops ⟨a'.1, a'.2, ha_inf⟩).2.2.2
                    a'.1 b'.1 a'.2 ha_inf b'.2 hb_inf).1
                  rw [show sys.supTotal x (sys.ofFiber_mem x a') (sys.ofFiber_mem x b') =
                      sys.supTotal (x₁ ⊓ y₁) ha_inf hb_inf from Subtype.ext hop_eq]
                  exact (ihS (x₁ ⊓ y₁) hinf_gt ha_inf hb_inf).2 fun z hz ↦ by
                    rcases hz with rfl | rfl <;> assumption
                · obtain ⟨⟨h0x₁_x, _⟩, _, _, _⟩ := sys.inter_eq_Icc hxx₁ ⟨a'.1, a'.2, ha_x₁⟩
                  obtain ⟨⟨h0y₁_x, _⟩, _, _, _⟩ := sys.inter_eq_Icc hxy₁ ⟨b'.1, b'.2, hb_y₁⟩
                  let c := sys.supTotal x (a := sys.botTotal x₁) (b := sys.botTotal y₁)
                    h0x₁_x h0y₁_x
                  have hc_x : c.1 ∈ sys.carrier x := sys.fiberSup_mem x h0x₁_x h0y₁_x
                  have hc_x₁ : c.1 ∈ sys.carrier x₁ := sys.glued_filter_mem_of_le hxx₁
                    (sys.fiberBot_mem x₁) (sys.fiberLe_fiberSup_left x h0x₁_x h0y₁_x)
                  have hc_y₁ : c.1 ∈ sys.carrier y₁ := sys.glued_filter_mem_of_le hxy₁
                    (sys.fiberBot_mem y₁) (sys.fiberLe_fiberSup_right x h0x₁_x h0y₁_x)
                  have hc_sup : c.1 ∈ sys.carrier (x₁ ⊔ y₁) :=
                    (sys.glued_inter_subset x₁ y₁ ⟨hc_x₁, hc_y₁⟩).2
                  obtain ⟨⟨h0sup_x, _⟩, _, _, _⟩ :=
                    sys.inter_eq_Icc (hxx₁.trans le_sup_left) ⟨c.1, hc_x, hc_sup⟩
                  have hc_eq_0sup : c = sys.botTotal (x₁ ⊔ y₁) :=
                    le_antisymm (sys.sumLe_of_fiberLe (sys.fiberSup_fiberLe h0x₁_x h0y₁_x
                      (sys.fiberLe_of_sumLe (sys.botTotal_mono le_sup_left) h0x₁_x h0sup_x)
                      (sys.fiberLe_of_sumLe (sys.botTotal_mono le_sup_right) h0y₁_x h0sup_x)))
                      (sys.sumLe_of_fiberLe (sys.fiberBot_fiberLe hc_sup))
                  have hc_le_e : c ≤ e := hc_eq_0sup ▸ (sys.isLUB_botTotal x₁ y₁).2 fun z hz ↦ by
                    rcases hz with rfl | rfl
                    · exact (sys.sumLe_of_fiberLe (sys.fiberBot_fiberLe ha₁_x₁)).trans ha₁e
                    · exact (sys.sumLe_of_fiberLe (sys.fiberBot_fiberLe hb₁_y₁)).trans hb₁e
                  have step_le_e : ∀ {z : S} {u' : sys.carrier x} (hz : x < z)
                      (hu_z : (sys.ofFiber x u').1 ∈ sys.carrier z) (hc_z : c.1 ∈ sys.carrier z)
                      (hue : sys.ofFiber x u' ≤ e),
                      sys.ofFiber x (u' ⊔ ⟨c.1, hc_x⟩) ≤ e := by
                    intro z u' hz hu_z hc_z hue
                    have hu_z' : u'.1 ∈ sys.carrier z := by simpa using hu_z
                    have hop := ((sys.inter_isInterval_and_ops ⟨u'.1, u'.2, hu_z'⟩).2.2.2
                      u'.1 c.1 u'.2 hu_z' hc_x hc_z).1
                    have h_eq : sys.ofFiber x (u' ⊔ ⟨c.1, hc_x⟩) =
                        sys.supTotal z (a := sys.ofFiber x u') (b := c) hu_z hc_z := by
                      apply Subtype.ext
                      have h1 : (u' ⊔ ⟨c.1, hc_x⟩).1 = sys.fiberSup x u'.2 hc_x := by
                        rw [sys.fiberSup_def]
                      rw [ofFiber_coe, supTotal_coe, h1]; convert hop using 2; simp
                    rw [h_eq]
                    exact (ihS z hz hu_z hc_z).2 fun w hw ↦ by
                      rcases hw with rfl | rfl <;> assumption
                  have hac_le_e := step_le_e hx_lt_x₁ ha_x₁ hc_x₁ hae
                  have hbc_le_e := step_le_e hx_lt_y₁ hb_y₁ hc_y₁ hbe
                  by_cases hca : c ≤ sys.ofFiber x a'
                  · by_cases hcb : c ≤ sys.ofFiber x b'
                    · have ha_sup : (sys.ofFiber x a').1 ∈ sys.carrier (x₁ ⊔ y₁) :=
                        (sys.mem_and_fiberLe_of_sumLe_of_sumLe (hc_eq_0sup ▸ hca)
                          ((sys.sumLe_of_fiberLe (sys.fiberLe_fiberTop a'.2)).trans
                            (sys.topTotal_mono (hxx₁.trans le_sup_left)))
                          (sys.fiberBot_mem _) (sys.fiberTop_mem _)).1
                      have hb_sup : (sys.ofFiber x b').1 ∈ sys.carrier (x₁ ⊔ y₁) :=
                        (sys.mem_and_fiberLe_of_sumLe_of_sumLe (hc_eq_0sup ▸ hcb)
                          ((sys.sumLe_of_fiberLe (sys.fiberLe_fiberTop b'.2)).trans
                            (sys.topTotal_mono (hxx₁.trans le_sup_left)))
                          (sys.fiberBot_mem _) (sys.fiberTop_mem _)).1
                      have hop := ((sys.inter_isInterval_and_ops ⟨a'.1, a'.2, ha_sup⟩).2.2.2
                        a'.1 b'.1 a'.2 ha_sup b'.2 hb_sup).1
                      rw [show sys.supTotal x (sys.ofFiber_mem x a') (sys.ofFiber_mem x b') =
                          sys.supTotal (x₁ ⊔ y₁) ha_sup hb_sup from Subtype.ext hop]
                      exact (ihS (x₁ ⊔ y₁) (lt_of_lt_of_le hx_lt_x₁ le_sup_left)
                        ha_sup hb_sup).2 fun z hz ↦ by rcases hz with rfl | rfl <;> assumption
                    · let bc' : sys.carrier x := b' ⊔ ⟨c.1, hc_x⟩
                      have hlt_b : b' < bc' := lt_of_le_of_ne le_sup_left fun heq ↦
                        hcb (sys.sumLe_of_fiberLe (sys.fiberLe_of_subtype_le hc_x b'.2
                          (heq ▸ (le_sup_right : ⟨c.1, hc_x⟩ ≤ b' ⊔ ⟨c.1, hc_x⟩))))
                      exact (sup_mono le_rfl hlt_b.le).trans ((ihP _ (Prod.Lex.right _
                        hlt_b)).2 fun z hz ↦ by
                        rcases hz with rfl | rfl <;> first | exact hae | exact hbc_le_e)
                  · let ac' : sys.carrier x := a' ⊔ ⟨c.1, hc_x⟩
                    have hlt_a : a' < ac' := lt_of_le_of_ne le_sup_left fun heq ↦
                      hca (sys.sumLe_of_fiberLe (sys.fiberLe_of_subtype_le hc_x a'.2
                        (heq ▸ (le_sup_right : ⟨c.1, hc_x⟩ ≤ a' ⊔ ⟨c.1, hc_x⟩))))
                    exact (sup_mono hlt_a.le le_rfl).trans ((ihP _ (Prod.Lex.left _ _
                      hlt_a)).2 fun z hz ↦ by
                      rcases hz with rfl | rfl <;> first | exact hac_le_e | exact hbe)

/-- **Statement (14*)**: If $a, b \in L_x$, then $a \sqcap_x b$ is the greatest lower bound of
$\{a, b\}$ in $L$. -/
theorem isGLB_of_mem [FiniteDimensionalOrder S]
    (hfin : ∀ s : S, FiniteDimensionalOrder (sys.carrier s))
    (x : S) {a b : sys.Total} (hax : a.1 ∈ sys.carrier x) (hbx : b.1 ∈ sys.carrier x) :
    IsGLB {a, b} (sys.infTotal x hax hbx) := by
  have hS_od : FiniteDimensionalOrder Sᵒᵈ := finiteDimensionalOrder_orderDual S
  obtain ⟨_, hlub⟩ := sys.dual.isLUB_of_mem (sys.dual_finiteDimensionalOrder hfin)
    (OrderDual.toDual x) (a := sys.toDualTotal a) (b := sys.toDualTotal b) hax hbx
  refine ⟨?_, ?_⟩
  · rintro z (rfl | rfl)
    · exact sys.sumLe_of_fiberLe (sys.fiberInf_fiberLe_left x hax hbx)
    · exact sys.sumLe_of_fiberLe (sys.fiberInf_fiberLe_right x hax hbx)
  · intro e he
    have he_ub : sys.toDualTotal e ∈
        upperBounds {sys.toDualTotal a, sys.toDualTotal b} := by
      rintro z (hz | hz) <;> rw [hz]
      · exact (sys.dual.total_le_iff_sumLe).mpr
          ((sys.dual_sumLe_iff).mpr ((sys.total_le_iff_sumLe).mp (he (Set.mem_insert _ _))))
      · exact (sys.dual.total_le_iff_sumLe).mpr ((sys.dual_sumLe_iff).mpr
          ((sys.total_le_iff_sumLe).mp (he (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    have h1 := (sys.dual.total_le_iff_sumLe).mp (hlub he_ub)
    exact (sys.dual_sumLe_iff).mp (by rw [← sys.toDualTotal_infTotal x hax hbx] at h1; exact h1)

end SGluedSystem

end GluedSumOrder

end Papers.arxiv_2409_10738
