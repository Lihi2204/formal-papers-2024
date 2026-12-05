module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03016.Souls

/-!
# Offspring of Souls — Sequence Algebra, Block Embeddings, and Definitions

Axiomatic definitions of dust, anti-dust, filling, and offspring of souls, together with sequence
orthogonality, dilation, equivalence, strict separation, reversal, anti-order concatenation, and
block embeddings, formalized under standard Lean axioms.

## Main declarations

* `SeqOrthogonal`, `SeqPointwiseDisjoint`, `seqInter`, `SeqDilates`, `SeqEquiv`,
  `SeqStrictlySeparated`: sequence orthogonality $\mathbf{r} \perp \mathbf{s}$, pointwise
  disjointness, intersection $\bar{r} \otimes \mathbf{s}$, dilation $\mathbf{s} \ssucc \mathbf{p}$,
  equivalence $\mathbf{r} \equiv \mathbf{s}$, and strict separation $\mathbf{r} \ll \mathbf{s}$.
* `seqRev`, `seqRevIter`, `mul_add_lt_mul`, `pos_right_of_fin_mul`, `antiOrder`, `antiOrderIter`,
  `blockEmbedPos`, `blockEmbedNeg`, `blockEmbed`, `seqAdd`, `seqBigAdd`, `SeqRevEquiv`,
  `SeqBefore`, `SeqSelfPrec`, `antiOrder_eq_seqBigAdd_pairs`: sequence inversion $I\mathbf{a}$,
  block index bounds, anti-order concatenation $\mathcal{A}$, block embeddings
  $\mathbf{p} \nnearrow_\varepsilon^K$, pointwise union $\oplus$, reverse equivalence
  $\stackrel{-1}{\equiv}$, support order $<$, and self-precedence $\prec_\oplus$.
* `IsDust`, `IsAntiDust`, `IsFilling`, `IsOffspringOfSouls`, `swapXYSoul`,
  `IsOffspringOfSouls.conj_swapXY`: dust, anti-dust, filling, offspring of souls, and coordinate
  transposition $I_{xy}$ symmetry.

## Source correspondence

* Sequence relations and operators: `main.tex` lines 790–798,
  842–850, 890–924, 1098, 1603.
* `IsDust`, `IsAntiDust`, `IsFilling`, `IsOffspringOfSouls`: ,
  (lines 804–838).

## Formalization Notes

* Section 3.2 line 791 writes $r(i) \cap s(i) = \emptyset$ for $\mathbf{r} \perp \mathbf{s}$,
  whereas Section 3.3 line 1603 recalls $\mathbf{r} \perp \mathbf{s}$ as
  $r(i) = \emptyset \vee s(i) = \emptyset$ for every $i$; `SeqOrthogonal` adopts the
  support-disjointness formulation of line 1603.
* Section 3.2 line 813 writes $\mathbf{s}(\bar{t}, \bar{t})$ in place of
  $\mathbf{s}(\bar{t}, \bar{t}_1)$ in item 4) of  (compare line 1088).
-/

public section

namespace Papers.arxiv_2407_03016

/-! ### 1. Sequence relations, reversal, anti-order, and block embeddings -/

/-- Support orthogonality $\mathbf{r} \perp \mathbf{s}$: at each index $i$, either
$r(i) = \emptyset$ or $s(i) = \emptyset$. -/
def SeqOrthogonal {n : ℕ} (r s : Fin n → Set Plane) : Prop :=
  ∀ i : Fin n, r i = ∅ ∨ s i = ∅

/-- Pointwise set disjointness $r(i) \cap s(i) = \emptyset$ at each index $i$. -/
def SeqPointwiseDisjoint {n : ℕ} (r s : Fin n → Set Plane) : Prop :=
  ∀ i : Fin n, r i ∩ s i = ∅

/-- Intersection $\bar{r} \otimes \mathbf{s}$ of a planar set $a$ with each entry of
$\mathbf{s}$. -/
def seqInter {n : ℕ} (a : Set Plane) (s : Fin n → Set Plane) (i : Fin n) : Set Plane :=
  a ∩ s i

/-- Dilation $\mathbf{s} \ssucc \mathbf{p}$: $\mathbf{s}$ embeds $\mathbf{p}$ along a strictly
increasing index map and is empty outside its range. -/
def SeqDilates {n k : ℕ} (s : Fin n → Set Plane) (p : Fin k → Set Plane) : Prop :=
  ∃ idx : Fin k → Fin n, StrictMono idx ∧ (∀ j : Fin k, s (idx j) = p j) ∧
    ∀ i : Fin n, i ∉ Set.range idx → s i = ∅

/-- Sequence equivalence $\mathbf{r} \equiv \mathbf{s}$: common dilation of a sequence
$\mathbf{p}$. -/
def SeqEquiv {m n : ℕ} (r : Fin m → Set Plane) (s : Fin n → Set Plane) : Prop :=
  ∃ (k : ℕ) (p : Fin k → Set Plane), SeqDilates r p ∧ SeqDilates s p

/-- Strict separation $\mathbf{r} \ll \mathbf{s}$: $r(k)$ and $s(l)$ are separated whenever
$k < l$. -/
def SeqStrictlySeparated {n : ℕ} (r s : Fin n → Set Plane) : Prop :=
  ∀ k l : Fin n, k < l → AreSeparated (r k) (s l)

theorem seqOrthogonal_def {n : ℕ} (r s : Fin n → Set Plane) :
    SeqOrthogonal r s = (∀ i : Fin n, r i = ∅ ∨ s i = ∅) := by rfl
@[simp, grind =] theorem seqOrthogonal_iff {n : ℕ} {r s : Fin n → Set Plane} :
    SeqOrthogonal r s ↔ ∀ i : Fin n, r i = ∅ ∨ s i = ∅ := by rfl
theorem SeqOrthogonal.symm {n : ℕ} {r s : Fin n → Set Plane} (h : SeqOrthogonal r s) :
    SeqOrthogonal s r := fun i ↦ (h i).symm
theorem SeqOrthogonal.seqPointwiseDisjoint {n : ℕ} {r s : Fin n → Set Plane}
    (h : SeqOrthogonal r s) : SeqPointwiseDisjoint r s := fun i ↦ by
  rcases h i with hi | hi <;> simp [hi]

theorem seqPointwiseDisjoint_def {n : ℕ} (r s : Fin n → Set Plane) :
    SeqPointwiseDisjoint r s = (∀ i : Fin n, r i ∩ s i = ∅) := by rfl
@[simp, grind =] theorem seqPointwiseDisjoint_iff {n : ℕ} {r s : Fin n → Set Plane} :
    SeqPointwiseDisjoint r s ↔ ∀ i : Fin n, r i ∩ s i = ∅ := by rfl

theorem seqInter_def {n : ℕ} (a : Set Plane) (s : Fin n → Set Plane) (i : Fin n) :
    seqInter a s i = a ∩ s i := by rfl
@[simp, grind =] theorem seqInter_apply {n : ℕ} (a : Set Plane) (s : Fin n → Set Plane)
    (i : Fin n) : seqInter a s i = a ∩ s i := by rfl
theorem seqInter_subset_left {n : ℕ} (a : Set Plane) (s : Fin n → Set Plane) (i : Fin n) :
    seqInter a s i ⊆ a := Set.inter_subset_left
theorem seqInter_subset_right {n : ℕ} (a : Set Plane) (s : Fin n → Set Plane) (i : Fin n) :
    seqInter a s i ⊆ s i := Set.inter_subset_right
theorem seqInter_image_of_inj {n : ℕ} {f : Plane → Plane} (hf : Function.Injective f)
    (a : Set Plane) (s : Fin n → Set Plane) :
    seqInter (f '' a) (fun i ↦ f '' s i) = fun i ↦ f '' seqInter a s i := by
  funext i; exact (Set.image_inter hf).symm

theorem seqDilates_def {n k : ℕ} (s : Fin n → Set Plane) (p : Fin k → Set Plane) :
    SeqDilates s p = (∃ idx : Fin k → Fin n, StrictMono idx ∧ (∀ j : Fin k, s (idx j) = p j) ∧
      ∀ i : Fin n, i ∉ Set.range idx → s i = ∅) := by rfl
@[simp, grind =] theorem seqDilates_iff {n k : ℕ} {s : Fin n → Set Plane} {p : Fin k → Set Plane} :
    SeqDilates s p ↔ ∃ idx : Fin k → Fin n, StrictMono idx ∧ (∀ j : Fin k, s (idx j) = p j) ∧
      ∀ i : Fin n, i ∉ Set.range idx → s i = ∅ := by rfl

theorem SeqDilates.refl {n : ℕ} (s : Fin n → Set Plane) : SeqDilates s s :=
  ⟨id, strictMono_id, fun _ ↦ rfl, fun i hi ↦ False.elim (hi ⟨i, rfl⟩)⟩

theorem SeqDilates.trans {n m k : ℕ} {s : Fin n → Set Plane} {q : Fin m → Set Plane}
    {p : Fin k → Set Plane} (hsq : SeqDilates s q) (hqp : SeqDilates q p) : SeqDilates s p := by
  obtain ⟨f, hf, hsf, hs0⟩ := hsq
  obtain ⟨g, hg, hqg, hq0⟩ := hqp
  refine ⟨f ∘ g, hf.comp hg, fun j ↦ (hsf (g j)).trans (hqg j), fun i hi ↦ ?_⟩
  by_cases hif : i ∈ Set.range f
  · obtain ⟨j, rfl⟩ := hif
    exact (hsf j).trans (hq0 j fun ⟨l, hl⟩ ↦ hi ⟨l, congrArg f hl⟩)
  · exact hs0 i hif

theorem SeqDilates.seqInter {n k : ℕ} {s : Fin n → Set Plane} {p : Fin k → Set Plane}
    (h : SeqDilates s p) (a : Set Plane) :
    SeqDilates (Papers.arxiv_2407_03016.seqInter a s)
      (Papers.arxiv_2407_03016.seqInter a p) := by
  obtain ⟨idx, hmono, heq, hemp⟩ := h
  exact ⟨idx, hmono, fun j ↦ by simp [heq j], fun i hi ↦ by simp [hemp i hi]⟩

theorem seqEquiv_def {m n : ℕ} (r : Fin m → Set Plane) (s : Fin n → Set Plane) :
    SeqEquiv r s = (∃ (k : ℕ) (p : Fin k → Set Plane), SeqDilates r p ∧ SeqDilates s p) := by rfl
@[simp, grind =] theorem seqEquiv_iff {m n : ℕ} {r : Fin m → Set Plane} {s : Fin n → Set Plane} :
    SeqEquiv r s ↔ ∃ (k : ℕ) (p : Fin k → Set Plane), SeqDilates r p ∧ SeqDilates s p := by rfl

theorem SeqEquiv.refl {n : ℕ} (r : Fin n → Set Plane) : SeqEquiv r r :=
  ⟨n, r, SeqDilates.refl r, SeqDilates.refl r⟩

theorem SeqEquiv.symm {m n : ℕ} {r : Fin m → Set Plane} {s : Fin n → Set Plane}
    (h : SeqEquiv r s) : SeqEquiv s r := by
  obtain ⟨k, p, hr, hs⟩ := h; exact ⟨k, p, hs, hr⟩

private theorem exists_reduced_seqDilates {n : ℕ} (r : Fin n → Set Plane) :
    ∃ (k : ℕ) (p : Fin k → Set Plane), (∀ j, p j ≠ ∅) ∧ SeqDilates r p := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ r i ≠ ∅
  let k := S.card
  let emb : Fin k ↪o Fin n := S.orderEmbOfFin rfl
  refine ⟨k, fun j ↦ r (emb j), fun j ↦ (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl j)).2,
    emb, emb.strictMono, fun _ ↦ rfl, fun i hi ↦ ?_⟩
  by_contra hne
  have hiS : i ∈ (S : Set (Fin n)) := Finset.mem_coe.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  rw [← Finset.range_orderEmbOfFin S rfl] at hiS
  exact hi hiS

private theorem seqDilates_support_iso {n k : ℕ} {r : Fin n → Set Plane} {p : Fin k → Set Plane}
    (hrp : SeqDilates r p) :
    ∃ e : { j : Fin k // p j ≠ ∅ } ≃o { i : Fin n // r i ≠ ∅ }, ∀ j, r (e j).1 = p j.1 := by
  obtain ⟨idx, hmono, heq, hemp⟩ := hrp
  have hmem : ∀ j : { j : Fin k // p j ≠ ∅ }, r (idx j.1) ≠ ∅ := fun j ↦ by
    rw [heq j.1]; exact j.2
  have hsurj : Function.Surjective
      (fun j : { j : Fin k // p j ≠ ∅ } ↦ (⟨idx j.1, hmem j⟩ : { i : Fin n // r i ≠ ∅ })) := by
    rintro ⟨i, hi⟩
    have hir : i ∈ Set.range idx := by by_contra hni; exact hi (hemp i hni)
    obtain ⟨j, rfl⟩ := hir
    exact ⟨⟨j, by rwa [← heq j]⟩, rfl⟩
  let emb : { j : Fin k // p j ≠ ∅ } ↪o { i : Fin n // r i ≠ ∅ } :=
    { toFun := fun j ↦ ⟨idx j.1, hmem j⟩
      inj' := fun a b hab ↦ Subtype.ext (hmono.injective (Subtype.ext_iff.mp hab))
      map_rel_iff' := fun {a b} ↦ hmono.le_iff_le }
  exact ⟨RelIso.ofSurjective emb hsurj, fun j ↦ heq j.1⟩

/-- Two set sequences are equivalent (`SeqEquiv`) if and only if there is an order isomorphism
between their non-empty support indices preserving the non-empty set entries. -/
theorem seqEquiv_iff_orderIso {m n : ℕ} {r : Fin m → Set Plane} {s : Fin n → Set Plane} :
    SeqEquiv r s ↔ ∃ e : { i : Fin m // r i ≠ ∅ } ≃o { j : Fin n // s j ≠ ∅ },
      ∀ a, r a.1 = s (e a).1 := by
  constructor
  · rintro ⟨k, p, hrp, hsp⟩
    obtain ⟨er, her⟩ := seqDilates_support_iso hrp
    obtain ⟨es, hes⟩ := seqDilates_support_iso hsp
    refine ⟨er.symm.trans es, fun a ↦ ?_⟩
    have ha := her (er.symm a)
    have hb := hes (er.symm a)
    simp only [OrderIso.apply_symm_apply] at ha
    exact ha.trans hb.symm
  · rintro ⟨e, he⟩
    obtain ⟨k, p, hp_ne, hrp⟩ := exists_reduced_seqDilates r
    obtain ⟨er, her⟩ := seqDilates_support_iso hrp
    let f : Fin k → Fin n := fun j ↦ (e (er ⟨j, hp_ne j⟩)).1
    have hf_mono : StrictMono f := fun a b hab ↦ by
      change (e (er ⟨a, hp_ne a⟩)).1 < (e (er ⟨b, hp_ne b⟩)).1
      exact e.strictMono (er.strictMono hab)
    refine ⟨k, p, hrp, f, hf_mono, fun j ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only [f]
      exact (he (er ⟨j, hp_ne j⟩)).symm.trans (her ⟨j, hp_ne j⟩)
    · by_contra hj_ne
      let b : { j : Fin n // s j ≠ ∅ } := ⟨j, hj_ne⟩
      let a := er.symm (e.symm b)
      apply hj
      refine ⟨a.1, ?_⟩
      change (e (er ⟨a.1, hp_ne a.1⟩)).1 = j
      have ha_eq : (⟨a.1, hp_ne a.1⟩ : { x : Fin k // p x ≠ ∅ }) = a := Subtype.ext rfl
      rw [ha_eq, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

theorem SeqEquiv.trans {l m n : ℕ} {q : Fin l → Set Plane} {r : Fin m → Set Plane}
    {s : Fin n → Set Plane} (hqr : SeqEquiv q r) (hrs : SeqEquiv r s) : SeqEquiv q s := by
  obtain ⟨e₁, he₁⟩ := seqEquiv_iff_orderIso.mp hqr
  obtain ⟨e₂, he₂⟩ := seqEquiv_iff_orderIso.mp hrs
  exact seqEquiv_iff_orderIso.mpr ⟨e₁.trans e₂, fun a ↦ (he₁ a).trans (he₂ (e₁ a))⟩

theorem SeqDilates.seqEquiv {n k : ℕ} {s : Fin n → Set Plane} {p : Fin k → Set Plane}
    (h : SeqDilates s p) : SeqEquiv s p := ⟨k, p, h, SeqDilates.refl p⟩

theorem SeqEquiv.seqInter {m n : ℕ} {r : Fin m → Set Plane} {s : Fin n → Set Plane}
    (h : SeqEquiv r s) (a : Set Plane) :
    SeqEquiv (Papers.arxiv_2407_03016.seqInter a r)
      (Papers.arxiv_2407_03016.seqInter a s) := by
  obtain ⟨k, p, hr, hs⟩ := h
  exact ⟨k, Papers.arxiv_2407_03016.seqInter a p, hr.seqInter a, hs.seqInter a⟩

theorem seqEquiv_image_of_inj {m n : ℕ} {f : Plane → Plane} (hf : Function.Injective f)
    {r : Fin m → Set Plane} {s : Fin n → Set Plane} :
    SeqEquiv (fun i ↦ f '' r i) (fun j ↦ f '' s j) ↔ SeqEquiv r s := by
  rw [seqEquiv_iff_orderIso, seqEquiv_iff_orderIso]
  constructor
  · rintro ⟨e, he⟩
    let er : { i : Fin m // r i ≠ ∅ } ≃o { i : Fin m // f '' r i ≠ ∅ } :=
      { toFun := fun a ↦ ⟨a.1, by simpa using a.2⟩
        invFun := fun a ↦ ⟨a.1, by simpa using a.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let es : { j : Fin n // f '' s j ≠ ∅ } ≃o { j : Fin n // s j ≠ ∅ } :=
      { toFun := fun b ↦ ⟨b.1, by simpa using b.2⟩
        invFun := fun b ↦ ⟨b.1, by simpa using b.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact ⟨(er.trans e).trans es, fun a ↦ (Set.image_eq_image hf).mp (he (er a))⟩
  · rintro ⟨e, he⟩
    let er : { i : Fin m // f '' r i ≠ ∅ } ≃o { i : Fin m // r i ≠ ∅ } :=
      { toFun := fun a ↦ ⟨a.1, by simpa using a.2⟩
        invFun := fun a ↦ ⟨a.1, by simpa using a.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    let es : { j : Fin n // s j ≠ ∅ } ≃o { j : Fin n // f '' s j ≠ ∅ } :=
      { toFun := fun b ↦ ⟨b.1, by simpa using b.2⟩
        invFun := fun b ↦ ⟨b.1, by simpa using b.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact ⟨(er.trans e).trans es, fun a ↦ congrArg (f '' ·) (he (er a))⟩

theorem seqStrictlySeparated_def {n : ℕ} (r s : Fin n → Set Plane) :
    SeqStrictlySeparated r s = (∀ k l : Fin n, k < l → AreSeparated (r k) (s l)) := by rfl
@[simp, grind =] theorem seqStrictlySeparated_iff {n : ℕ} {r s : Fin n → Set Plane} :
    SeqStrictlySeparated r s ↔ ∀ k l : Fin n, k < l → AreSeparated (r k) (s l) := by rfl

theorem seqStrictlySeparated_image_swapXY_iff {n : ℕ} {r s : Fin n → Set Plane} :
    SeqStrictlySeparated (fun i ↦ swapXY '' r i) (fun i ↦ swapXY '' s i) ↔
      SeqStrictlySeparated r s :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ areSeparated_image_swapXY_iff

theorem seqOrthogonal_image_of_inj {n : ℕ} {f : Plane → Plane}
    {r s : Fin n → Set Plane} :
    SeqOrthogonal (fun i ↦ f '' r i) (fun i ↦ f '' s i) ↔ SeqOrthogonal r s :=
  forall_congr' fun i ↦ by simp

/-- Sequence inversion $I\mathbf{a} = (a(m - 1 - k))_{0 \le k < m}$. -/
def seqRev {α : Type*} {m : ℕ} (a : Fin m → α) (k : Fin m) : α :=
  a k.rev

/-- Iterated sequence inversion $I^K \mathbf{a}$ ($I^0 \mathbf{a} = \mathbf{a}$,
$I^{K + 1}\mathbf{a} = I(I^K \mathbf{a})$). -/
def seqRevIter {α : Type*} {m : ℕ} : ℕ → (Fin m → α) → (Fin m → α)
  | 0, a => a
  | K + 1, a => seqRev (seqRevIter K a)

theorem seqRev_def {α : Type*} {m : ℕ} (a : Fin m → α) (k : Fin m) :
    seqRev a k = a k.rev := by rfl
@[simp, grind =] theorem seqRev_apply {α : Type*} {m : ℕ} (a : Fin m → α) (k : Fin m) :
    seqRev a k = a k.rev := by rfl
@[simp] theorem seqRev_seqRev {α : Type*} {m : ℕ} (a : Fin m → α) :
    seqRev (seqRev a) = a := by funext k; simp
@[simp] theorem seqRevIter_zero {α : Type*} {m : ℕ} (a : Fin m → α) :
    seqRevIter 0 a = a := by rfl
@[simp] theorem seqRevIter_succ {α : Type*} {m : ℕ} (K : ℕ) (a : Fin m → α) :
    seqRevIter (K + 1) a = seqRev (seqRevIter K a) := by rfl

theorem seqRevIter_of_even {α : Type*} {m : ℕ} {K : ℕ} (hK : Even K) (a : Fin m → α) :
    seqRevIter K a = a := by
  obtain ⟨j, rfl⟩ := hK
  induction j with
  | zero => rfl
  | succ j ih =>
    have hstep : j + 1 + (j + 1) = (j + j) + 2 := by ring
    rw [hstep, seqRevIter_succ, seqRevIter_succ, seqRev_seqRev, ih]

theorem seqRevIter_of_odd {α : Type*} {m : ℕ} {K : ℕ} (hK : Odd K) (a : Fin m → α) :
    seqRevIter K a = seqRev a := by
  obtain ⟨j, rfl⟩ := hK
  rw [seqRevIter_succ, seqRevIter_of_even ⟨j, two_mul j⟩]

theorem firstEntry_seqRev {α : Type*} {m : ℕ} (a : Fin m → Set α) :
    firstEntry (seqRev a) = lastEntry a := by
  rw [firstEntry_def, lastEntry_def]
  split_ifs with hm
  · exact congrArg a (Fin.ext (by simp [Fin.val_rev]))
  · rfl

theorem lastEntry_seqRev {α : Type*} {m : ℕ} (a : Fin m → Set α) :
    lastEntry (seqRev a) = firstEntry a := by
  rw [← firstEntry_seqRev (seqRev a), seqRev_seqRev]

theorem seqFullUnion_seqRev {m : ℕ} (t : Fin m → Set Plane) :
    seqFullUnion (seqRev t) = seqFullUnion t := by
  ext x; simp only [mem_seqFullUnion_iff, seqRev_apply]
  exact ⟨fun ⟨i, hx⟩ ↦ ⟨i.rev, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i.rev, by simpa using hx⟩⟩

theorem seqFullUnion_seqRevIter {m : ℕ} (K : ℕ) (t : Fin m → Set Plane) :
    seqFullUnion (seqRevIter K t) = seqFullUnion t := by
  rcases Nat.even_or_odd K with hK | hK
  · rw [seqRevIter_of_even hK]
  · rw [seqRevIter_of_odd hK, seqFullUnion_seqRev]

theorem oddMask_seqRev {m : ℕ} (hm : Even m) (s : Fin m → Set Plane) :
    oddMask (seqRev s) = seqRev (evenMask s) := by
  obtain ⟨d, rfl⟩ := hm
  funext k
  have hrev : k.rev.val = d + d - (k.val + 1) := Fin.val_rev k
  have hk_lt : k.val < d + d := k.isLt
  rcases Nat.mod_two_eq_zero_or_one k.val with hk0 | hk1
  · have h1 : k.rev.val % 2 = 1 := by omega
    rw [oddMask_of_mod_eq_zero _ hk0, seqRev_apply, seqRev_apply, evenMask_of_mod_eq_one _ h1]
  · have h0 : k.rev.val % 2 = 0 := by omega
    rw [oddMask_of_mod_eq_one _ hk1, seqRev_apply, evenMask_of_mod_eq_zero _ h0]

theorem evenMask_seqRev {m : ℕ} (hm : Even m) (s : Fin m → Set Plane) :
    evenMask (seqRev s) = seqRev (oddMask s) := by
  have h := congrArg seqRev (oddMask_seqRev hm (seqRev s))
  rw [seqRev_seqRev, seqRev_seqRev] at h
  exact h.symm

theorem forwardDiff_seqRev {m : ℕ} (t : Fin m → Set Plane) :
    forwardDiff (seqRev t) = seqRev (backwardDiff t) := by
  funext k
  have hrev : k.rev.val = m - (k.val + 1) := Fin.val_rev k
  have hk_lt : k.val < m := k.isLt
  by_cases hk0 : 0 < k.val
  · have hk1 : k.rev.val + 1 < m := by omega
    rw [forwardDiff_of_pos _ hk0, seqRev_apply, seqRev_apply, seqRev_apply,
      backwardDiff_of_lt _ hk1]
    exact congrArg (t k.rev \ t ·) (Fin.ext (by simp [Fin.val_rev]; omega))
  · have hk_eq : k = ⟨0, Nat.zero_lt_of_lt k.isLt⟩ := Fin.ext (show k.val = 0 by omega)
    have hk1 : m ≤ k.rev.val + 1 := by omega
    rw [seqRev_apply, backwardDiff_of_ge _ hk1, hk_eq, forwardDiff_zero]

theorem backwardDiff_seqRev {m : ℕ} (t : Fin m → Set Plane) :
    backwardDiff (seqRev t) = seqRev (forwardDiff t) := by
  have h := congrArg seqRev (forwardDiff_seqRev (seqRev t))
  rw [seqRev_seqRev, seqRev_seqRev] at h
  exact h.symm

theorem IsSoulSeq.seqRev {m : ℕ} {t t₁ : Fin m → Set Plane} (h : IsSoulSeq t t₁) :
    IsSoulSeq (Papers.arxiv_2407_03016.seqRev t)
      (Papers.arxiv_2407_03016.seqRev t₁) :=
  isSoulSeq_iff.mpr fun k ↦ isSoulSeq_iff.mp h k.rev

theorem IsRegularSoulSeq.seqRev {m : ℕ} {t t₁ : Fin m → Set Plane} (h : IsRegularSoulSeq t t₁) :
    IsRegularSoulSeq (Papers.arxiv_2407_03016.seqRev t)
      (Papers.arxiv_2407_03016.seqRev t₁) := by
  refine isRegularSoulSeq_iff.mpr ⟨h.pos, h.even, h.isSoulSeq.seqRev, ?_, ?_⟩
  · rw [oddMask_seqRev h.even, forwardDiff_seqRev, h.evenMask_eq]
  · rw [evenMask_seqRev h.even, backwardDiff_seqRev, h.oddMask_eq]

theorem IsRegularSoulSeq.seqRevIter {m : ℕ} (K : ℕ) {t t₁ : Fin m → Set Plane}
    (h : IsRegularSoulSeq t t₁) :
    IsRegularSoulSeq (Papers.arxiv_2407_03016.seqRevIter K t)
      (Papers.arxiv_2407_03016.seqRevIter K t₁) := by
  rcases Nat.even_or_odd K with hK | hK
  · rwa [seqRevIter_of_even hK, seqRevIter_of_even hK]
  · rw [seqRevIter_of_odd hK, seqRevIter_of_odd hK]; exact h.seqRev

theorem mul_add_lt_mul {M m' : ℕ} (K : Fin M) (k : Fin m') :
    K.val * m' + k.val < M * m' := by
  calc K.val * m' + k.val < K.val * m' + m' := Nat.add_lt_add_left k.isLt _
    _ = (K.val + 1) * m' := (Nat.succ_mul K.val m').symm
    _ ≤ M * m' := Nat.mul_le_mul_right m' (Nat.succ_le_of_lt K.isLt)

theorem pos_right_of_fin_mul {M m' : ℕ} (idx : Fin (M * m')) : 0 < m' :=
  Nat.pos_of_ne_zero fun h0 ↦ by have h := idx.isLt; simp [h0] at h

/-- Anti-order concatenation $\mathcal{A}(\mathbf{a}(K); 1 \le K \le M)$ of $M$ sequences of
length $m'$. -/
def antiOrder {α : Type*} {M m' : ℕ} (a : Fin M → Fin m' → α) (idx : Fin (M * m')) : α :=
  have hm' : 0 < m' := pos_right_of_fin_mul idx
  let K : Fin M := ⟨idx.val / m', (Nat.div_lt_iff_lt_mul hm').mpr idx.isLt⟩
  let k : Fin m' := ⟨idx.val % m', Nat.mod_lt idx.val hm'⟩
  seqRevIter K.val (a K) k

theorem antiOrder_def {α : Type*} {M m' : ℕ} (a : Fin M → Fin m' → α) (idx : Fin (M * m')) :
    antiOrder a idx =
      (have hm' : 0 < m' := pos_right_of_fin_mul idx
       seqRevIter (idx.val / m') (a ⟨idx.val / m', (Nat.div_lt_iff_lt_mul hm').mpr idx.isLt⟩)
         ⟨idx.val % m', Nat.mod_lt idx.val hm'⟩) := by rfl

@[simp] theorem antiOrder_block_apply {α : Type*} {M m' : ℕ} (a : Fin M → Fin m' → α)
    (K : Fin M) (k : Fin m') :
    antiOrder a ⟨K.val * m' + k.val, mul_add_lt_mul K k⟩ = seqRevIter K.val (a K) k := by
  have hm' : 0 < m' := Nat.zero_lt_of_lt k.isLt
  have hdiv : (K.val * m' + k.val) / m' = K.val := by
    rw [mul_comm, Nat.mul_add_div hm', Nat.div_eq_of_lt k.isLt, add_zero]
  have hmod : (K.val * m' + k.val) % m' = k.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  rw [antiOrder_def]
  dsimp only
  have hK : (⟨(K.val * m' + k.val) / m',
      (Nat.div_lt_iff_lt_mul hm').mpr (mul_add_lt_mul K k)⟩ : Fin M) = K := Fin.ext hdiv
  have hk : (⟨(K.val * m' + k.val) % m',
      Nat.mod_lt (K.val * m' + k.val) hm'⟩ : Fin m') = k := Fin.ext hmod
  rw [hK, hk, hdiv]

/-- Recursive concatenation $I^0 \mathbf{a}(0) \circ \dots \circ I^{M - 1} \mathbf{a}(M - 1)$
matching the explicit iterated `seqConcat` presentation of $\mathcal{A}$. -/
def antiOrderIter {α : Type*} {m' : ℕ} : ∀ {M : ℕ}, (Fin M → Fin m' → α) → Fin (M * m') → α
  | 0, _, idx => Fin.elim0 (Fin.cast (Nat.zero_mul m') idx)
  | M + 1, a, idx =>
    seqConcat (antiOrderIter (fun K : Fin M ↦ a K.castSucc))
      (seqRevIter M (a (Fin.last M)))
      (Fin.cast (Nat.succ_mul M m') idx)

theorem antiOrder_eq_antiOrderIter {α : Type*} {M m' : ℕ} (a : Fin M → Fin m' → α) :
    antiOrder a = antiOrderIter a := by
  induction M with
  | zero => funext idx; exact Fin.elim0 (Fin.cast (Nat.zero_mul m') idx)
  | succ M ih =>
    funext idx
    have hm' : 0 < m' := pos_right_of_fin_mul idx
    let cidx : Fin (M * m' + m') := Fin.cast (Nat.succ_mul M m') idx
    change antiOrder a idx =
      seqConcat (antiOrderIter (fun K : Fin M ↦ a K.castSucc))
        (seqRevIter M (a (Fin.last M))) cidx
    rw [← ih (fun K : Fin M ↦ a K.castSucc)]
    by_cases hlt : idx.val < M * m'
    · rw [seqConcat_apply_lt _ _ hlt, antiOrder_def, antiOrder_def]
      rfl
    · have hge : M * m' ≤ idx.val := Nat.le_of_not_lt hlt
      have hlt_top : idx.val < M * m' + m' := Nat.succ_mul M m' ▸ idx.isLt
      rw [seqConcat_apply_ge _ _ hge, antiOrder_def]
      dsimp only
      have hdiv : idx.val / m' = M := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm').mpr idx.isLt)
        · exact (Nat.le_div_iff_mul_le hm').mpr hge
      have hmod : idx.val % m' = idx.val - M * m' := by
        have hmul : M * m' = m' * M := Nat.mul_comm M m'
        have h1 : idx.val = m' * M + (idx.val - M * m') := by omega
        conv_lhs => rw [h1]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hK : (⟨idx.val / m', (Nat.div_lt_iff_lt_mul hm').mpr idx.isLt⟩ : Fin (M + 1)) =
          Fin.last M := Fin.ext hdiv
      have hk : (⟨idx.val % m', Nat.mod_lt idx.val hm'⟩ : Fin m') =
          ⟨cidx.val - M * m', Nat.sub_lt_left_of_lt_add hge cidx.isLt⟩ := Fin.ext hmod
      rw [hK, hk, hdiv]

/-- Positive block embedding $\mathbf{p} \nnearrow_1^K$ into the $K$-th block of length $m'$. -/
def blockEmbedPos {M m' : ℕ} (K : Fin M) (p : Fin m' → Set Plane)
    (idx : Fin (M * m')) : Set Plane :=
  if h : K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m' then
    p ⟨idx.val - K.val * m', Nat.sub_lt_left_of_lt_add h.1 (Nat.succ_mul K.val m' ▸ h.2)⟩
  else ∅

/-- Negative block embedding $\mathbf{p} \nnearrow_{-1}^K = (I\mathbf{p}) \nnearrow_1^K$. -/
def blockEmbedNeg {M m' : ℕ} (K : Fin M) (p : Fin m' → Set Plane) : Fin (M * m') → Set Plane :=
  blockEmbedPos K (seqRev p)

/-- Signed block embedding $\mathbf{p} \nnearrow_\varepsilon^K$ for $\varepsilon \in \{1, -1\}$. -/
def blockEmbed {M m' : ℕ} (ε : ℤ) (K : Fin M) (p : Fin m' → Set Plane) :
    Fin (M * m') → Set Plane :=
  if ε = 1 then blockEmbedPos K p else if ε = -1 then blockEmbedNeg K p else fun _ ↦ ∅

/-- Pointwise union $(\mathbf{r} \oplus \mathbf{s})(i) = r(i) \cup s(i)$ of set sequences. -/
def seqAdd {N : ℕ} (r s : Fin N → Set Plane) (i : Fin N) : Set Plane :=
  r i ∪ s i

/-- Indexed pointwise union $\bigoplus_{J} \mathbf{s}_J$ of a family of set sequences. -/
def seqBigAdd {J_len N : ℕ} (s : Fin J_len → Fin N → Set Plane) (i : Fin N) : Set Plane :=
  ⋃ J : Fin J_len, s J i

/-- Reverse equivalence $\mathbf{r} \stackrel{-1}{\equiv} \mathbf{s}$: there is a strictly
decreasing bijection between the non-empty support indices of $\mathbf{r}$ and $\mathbf{s}$
preserving the set entries. -/
def SeqRevEquiv {N : ℕ} (r s : Fin N → Set Plane) : Prop :=
  ∃ e : { i : Fin N // r i ≠ ∅ } ≃ { j : Fin N // s j ≠ ∅ },
    (∀ a b, a < b ↔ e b < e a) ∧ ∀ a, r a.1 = s (e a).1

/-- Support ordering $\mathbf{r} < \mathbf{s}$: every non-empty index of $\mathbf{r}$ strictly
precedes every non-empty index of $\mathbf{s}$. -/
def SeqBefore {N : ℕ} (r s : Fin N → Set Plane) : Prop :=
  ∀ i j : Fin N, r i ≠ ∅ → s j ≠ ∅ → i < j

/-- Self-precedence $\mathbf{r} \prec_\oplus \mathbf{s}$ defined as
$\mathbf{r} \prec_{\mathbf{r} \oplus \mathbf{s}} \mathbf{s}$. -/
def SeqSelfPrec {N : ℕ} (r s : Fin N → Set Plane) : Prop :=
  seqPrec (seqAdd r s) r s

theorem blockEmbedPos_def {M m' : ℕ} (K : Fin M) (p : Fin m' → Set Plane) (idx : Fin (M * m')) :
    blockEmbedPos K p idx =
      if h : K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m' then
        p ⟨idx.val - K.val * m', Nat.sub_lt_left_of_lt_add h.1 (Nat.succ_mul K.val m' ▸ h.2)⟩
      else ∅ := by rfl

theorem blockEmbedNeg_def {M m' : ℕ} (K : Fin M) (p : Fin m' → Set Plane) :
    blockEmbedNeg K p = blockEmbedPos K (seqRev p) := by rfl

theorem blockEmbed_def {M m' : ℕ} (ε : ℤ) (K : Fin M) (p : Fin m' → Set Plane) :
    blockEmbed ε K p =
      if ε = 1 then blockEmbedPos K p else if ε = -1 then blockEmbedNeg K p else fun _ ↦ ∅ := by
  rfl

@[simp] theorem blockEmbed_one {M m' : ℕ} (K : Fin M) (p : Fin m' → Set Plane) :
    blockEmbed 1 K p = blockEmbedPos K p := by rw [blockEmbed_def]; simp

@[simp] theorem blockEmbed_neg_one {M m' : ℕ} (K : Fin M) (p : Fin m' → Set Plane) :
    blockEmbed (-1) K p = blockEmbedNeg K p := by rw [blockEmbed_def]; simp

@[simp] theorem blockEmbedPos_apply_self {M m' : ℕ} (K : Fin M) (p : Fin m' → Set Plane)
    (k : Fin m') :
    blockEmbedPos K p ⟨K.val * m' + k.val, mul_add_lt_mul K k⟩ = p k := by
  rw [blockEmbedPos_def]
  split_ifs with h
  · exact congrArg p (Fin.ext (by dsimp only; omega))
  · exfalso
    refine h ⟨Nat.le_add_right _ _, ?_⟩
    dsimp only; rw [Nat.succ_mul]
    exact Nat.add_lt_add_left k.isLt _

@[simp] theorem blockEmbedNeg_apply_self {M m' : ℕ} (K : Fin M) (p : Fin m' → Set Plane)
    (k : Fin m') :
    blockEmbedNeg K p ⟨K.val * m' + k.val, mul_add_lt_mul K k⟩ = p k.rev :=
  blockEmbedPos_apply_self K (seqRev p) k

theorem blockEmbedPos_eq_empty_of_not_in_block {M m' : ℕ} (K : Fin M) (p : Fin m' → Set Plane)
    {idx : Fin (M * m')} (h : ¬ (K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m')) :
    blockEmbedPos K p idx = ∅ := by
  rw [blockEmbedPos_def]
  exact dite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

theorem blockEmbed_eq_empty_of_div_ne {M m' : ℕ} (hm' : 0 < m') (ε : ℤ) (K : Fin M)
    (p : Fin m' → Set Plane) {idx : Fin (M * m')} (hne : idx.val / m' ≠ K.val) :
    blockEmbed ε K p idx = ∅ := by
  have hnot : ¬ (K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m') := by
    rintro ⟨hlo, hhi⟩
    apply hne
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm').mpr hhi)
    · exact (Nat.le_div_iff_mul_le hm').mpr hlo
  rw [blockEmbed_def]
  split_ifs
  · exact blockEmbedPos_eq_empty_of_not_in_block K p hnot
  · exact blockEmbedPos_eq_empty_of_not_in_block K (seqRev p) hnot
  · rfl

theorem blockEmbed_mem_bounds {M m' : ℕ} {ε : ℤ} {K : Fin M} {p : Fin m' → Set Plane}
    {idx : Fin (M * m')} (hne : blockEmbed ε K p idx ≠ ∅) :
    K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m' := by
  by_contra hnot
  apply hne
  rw [blockEmbed_def]
  split_ifs
  · exact blockEmbedPos_eq_empty_of_not_in_block K p hnot
  · exact blockEmbedPos_eq_empty_of_not_in_block K (seqRev p) hnot
  · rfl

theorem seqAdd_def {N : ℕ} (r s : Fin N → Set Plane) (i : Fin N) :
    seqAdd r s i = r i ∪ s i := by rfl
@[simp, grind =] theorem seqAdd_apply {N : ℕ} (r s : Fin N → Set Plane) (i : Fin N) :
    seqAdd r s i = r i ∪ s i := by rfl
theorem seqAdd_comm {N : ℕ} (r s : Fin N → Set Plane) : seqAdd r s = seqAdd s r := by
  funext i; exact Set.union_comm (r i) (s i)
theorem seqAdd_assoc {N : ℕ} (q r s : Fin N → Set Plane) :
    seqAdd (seqAdd q r) s = seqAdd q (seqAdd r s) := by
  funext i; exact Set.union_assoc (q i) (r i) (s i)

theorem seqBigAdd_def {J_len N : ℕ} (s : Fin J_len → Fin N → Set Plane) (i : Fin N) :
    seqBigAdd s i = ⋃ J : Fin J_len, s J i := by rfl
@[simp, grind =] theorem seqBigAdd_apply {J_len N : ℕ} (s : Fin J_len → Fin N → Set Plane)
    (i : Fin N) : seqBigAdd s i = ⋃ J : Fin J_len, s J i := by rfl

theorem seqRevEquiv_def {N : ℕ} (r s : Fin N → Set Plane) :
    SeqRevEquiv r s = (∃ e : { i : Fin N // r i ≠ ∅ } ≃ { j : Fin N // s j ≠ ∅ },
      (∀ a b, a < b ↔ e b < e a) ∧ ∀ a, r a.1 = s (e a).1) := by rfl
@[simp, grind =] theorem seqRevEquiv_iff {N : ℕ} {r s : Fin N → Set Plane} :
    SeqRevEquiv r s ↔ ∃ e : { i : Fin N // r i ≠ ∅ } ≃ { j : Fin N // s j ≠ ∅ },
      (∀ a b, a < b ↔ e b < e a) ∧ ∀ a, r a.1 = s (e a).1 := by rfl

theorem SeqRevEquiv.symm {N : ℕ} {r s : Fin N → Set Plane} (h : SeqRevEquiv r s) :
    SeqRevEquiv s r := by
  obtain ⟨e, hord, heq⟩ := h
  refine ⟨e.symm, fun a b ↦ ?_, fun b ↦ ?_⟩
  · conv_lhs => rw [← e.apply_symm_apply a, ← e.apply_symm_apply b]
    exact (hord (e.symm b) (e.symm a)).symm
  · have hb := heq (e.symm b)
    rw [e.apply_symm_apply] at hb
    exact hb.symm

theorem seqBefore_def {N : ℕ} (r s : Fin N → Set Plane) :
    SeqBefore r s = (∀ i j : Fin N, r i ≠ ∅ → s j ≠ ∅ → i < j) := by rfl
@[simp, grind =] theorem seqBefore_iff {N : ℕ} {r s : Fin N → Set Plane} :
    SeqBefore r s ↔ ∀ i j : Fin N, r i ≠ ∅ → s j ≠ ∅ → i < j := by rfl

theorem seqSelfPrec_def {N : ℕ} (r s : Fin N → Set Plane) :
    SeqSelfPrec r s = seqPrec (seqAdd r s) r s := by rfl
@[simp, grind =] theorem seqSelfPrec_iff {N : ℕ} {r s : Fin N → Set Plane} :
    SeqSelfPrec r s ↔ seqPrec (seqAdd r s) r s := by rfl

/-- Block-sum representation of `antiOrder` over even parent count $M = 2d$ matching the
$\bigoplus_{1 \le J \le M/2}$ decomposition of $\mathbf{t}^A$ and $\mathbf{t}_1^A$. -/
theorem antiOrder_eq_seqBigAdd_pairs {d m' : ℕ} (a : Fin (2 * d) → Fin m' → Set Plane) :
    antiOrder a = seqBigAdd (fun J : Fin d ↦
      seqAdd (blockEmbedPos ⟨2 * J.val, by omega⟩ (a ⟨2 * J.val, by omega⟩))
        (blockEmbedNeg ⟨2 * J.val + 1, by omega⟩ (a ⟨2 * J.val + 1, by omega⟩))) := by
  funext idx; ext x
  have hm' : 0 < m' := pos_right_of_fin_mul idx
  let K₀ : Fin (2 * d) := ⟨idx.val / m', (Nat.div_lt_iff_lt_mul hm').mpr idx.isLt⟩
  let k : Fin m' := ⟨idx.val % m', Nat.mod_lt idx.val hm'⟩
  have hidx_eq : idx = ⟨K₀.val * m' + k.val, mul_add_lt_mul K₀ k⟩ :=
    Fin.ext ((Nat.div_add_mod idx.val m').symm.trans
      (congrArg (· + idx.val % m') (Nat.mul_comm m' (idx.val / m'))))
  let J₀ : Fin d := ⟨K₀.val / 2, by omega⟩
  simp only [seqBigAdd_apply, Set.mem_iUnion, seqAdd_apply, Set.mem_union]
  constructor
  · intro hx
    rw [hidx_eq, antiOrder_block_apply] at hx
    refine ⟨J₀, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one K₀.val with h0 | h1
    · left
      have hK_eq : (⟨2 * J₀.val, by omega⟩ : Fin (2 * d)) = K₀ :=
        Fin.ext (by dsimp only [J₀]; omega)
      rw [hidx_eq, hK_eq, blockEmbedPos_apply_self]
      rwa [seqRevIter_of_even ⟨J₀.val, by dsimp only [J₀]; omega⟩] at hx
    · right
      have hK_eq : (⟨2 * J₀.val + 1, by omega⟩ : Fin (2 * d)) = K₀ :=
        Fin.ext (by dsimp only [J₀]; omega)
      rw [hidx_eq, hK_eq, blockEmbedNeg_apply_self]
      rwa [seqRevIter_of_odd ⟨J₀.val, by dsimp only [J₀]; omega⟩] at hx
  · rintro ⟨J, hpos | hneg⟩
    · have hne : blockEmbed 1 ⟨2 * J.val, by omega⟩ (a ⟨2 * J.val, by omega⟩) idx ≠ ∅ := by
        rw [blockEmbed_one]; exact Set.nonempty_iff_ne_empty.mp ⟨x, hpos⟩
      have hb := blockEmbed_mem_bounds hne
      have hKJ : K₀.val = 2 * J.val := by
        dsimp only [K₀]
        exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm').mpr hb.2))
          ((Nat.le_div_iff_mul_le hm').mpr hb.1)
      have hK_eq : (⟨2 * J.val, by omega⟩ : Fin (2 * d)) = K₀ := Fin.ext hKJ.symm
      rw [hidx_eq, antiOrder_block_apply, seqRevIter_of_even ⟨J.val, by omega⟩]
      rw [hidx_eq, hK_eq, blockEmbedPos_apply_self] at hpos
      exact hpos
    · have hne : blockEmbed (-1) ⟨2 * J.val + 1, by omega⟩
          (a ⟨2 * J.val + 1, by omega⟩) idx ≠ ∅ := by
        rw [blockEmbed_neg_one]; exact Set.nonempty_iff_ne_empty.mp ⟨x, hneg⟩
      have hb := blockEmbed_mem_bounds hne
      have hKJ : K₀.val = 2 * J.val + 1 := by
        dsimp only [K₀]
        exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm').mpr hb.2))
          ((Nat.le_div_iff_mul_le hm').mpr hb.1)
      have hK_eq : (⟨2 * J.val + 1, by omega⟩ : Fin (2 * d)) = K₀ := Fin.ext hKJ.symm
      rw [hidx_eq, antiOrder_block_apply, seqRevIter_of_odd ⟨J.val, by omega⟩]
      rw [hidx_eq, hK_eq, blockEmbedNeg_apply_self] at hneg
      exact hneg

/-! ### 2. Dust, anti-dust, filling, offspring of souls, and regularity of anti-order -/

/-- A soul-indexed family of set sequences $\mathbf{s}$ of length $m'$ on $\tau$ is a dust if
$t_1 \otimes \mathbf{s}(t, t_1)$ and $(t \setminus t_1) \otimes \mathbf{s}(t, t_1)$ are orthogonal
and strictly separated, and their `SeqEquiv` classes depend only on $t_1$ and $t \setminus t_1$
respectively. -/
def IsDust (τ : Set (Set Plane × Set Plane)) {m' : ℕ}
    (s : (Set Plane × Set Plane) → Fin m' → Set Plane) : Prop :=
  ∀ p ∈ τ, SeqOrthogonal (seqInter p.2 (s p)) (seqInter (p.1 \ p.2) (s p)) ∧
    SeqStrictlySeparated (seqInter p.2 (s p)) (seqInter (p.1 \ p.2) (s p)) ∧
    (∀ q ∈ τ, p.2 = q.2 → SeqEquiv (seqInter p.2 (s p)) (seqInter q.2 (s q))) ∧
    (∀ q ∈ τ, p.1 \ p.2 = q.1 \ q.2 →
      SeqEquiv (seqInter (p.1 \ p.2) (s p)) (seqInter (q.1 \ q.2) (s q)))

/-- A soul-indexed family $\mathbf{r}$ on $\tau$ is an anti-dust if $\mathbf{r}(t, t_1)$ up to
`SeqEquiv` depends only on the base $t$. -/
def IsAntiDust (τ : Set (Set Plane × Set Plane)) {m' : ℕ}
    (r : (Set Plane × Set Plane) → Fin m' → Set Plane) : Prop :=
  ∀ p ∈ τ, ∀ q ∈ τ, p.1 = q.1 → SeqEquiv (r p) (r q)

/-- A soul-indexed family $\mathbf{q}$ on $\tau$ is a filling if $\bigcup \mathbf{q}(t, t_1) = t$,
$\mathbf{J}\mathbf{q}(t, t_1)$ depends only on $t \setminus t_1$, and
$\mathbf{S}\mathbf{q}(t, t_1)$ depends only on $t$. -/
def IsFilling (τ : Set (Set Plane × Set Plane)) {m' : ℕ}
    (f : (Set Plane × Set Plane) → Fin m' → Set Plane) : Prop :=
  ∀ p ∈ τ, p.1 = seqFullUnion (f p) ∧
    (∀ q ∈ τ, p.1 \ p.2 = q.1 \ q.2 → firstEntry (f p) = firstEntry (f q)) ∧
    (∀ q ∈ τ, p.1 = q.1 → lastEntry (f p) = lastEntry (f q))

/-- Offspring of souls of even positive length $m'$ on $\tau$ with values in $\tau'$. -/
def IsOffspringOfSouls (τ τ' : Set (Set Plane × Set Plane)) (m' : ℕ)
    (t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) : Prop :=
  0 < m' ∧ Even m' ∧
    (∀ p ∈ τ, ∀ k : Fin m', (t' p k, t₁' p k) ∈ τ') ∧
    (∀ p ∈ τ, IsSoulPopulation (t' p) (t₁' p)) ∧
    IsDust τ (fun p ↦ oddMask (t₁' p)) ∧
    IsAntiDust τ (fun p ↦ evenMask (t₁' p)) ∧
    IsFilling τ t'

theorem isDust_def (τ : Set (Set Plane × Set Plane)) {m' : ℕ}
    (s : (Set Plane × Set Plane) → Fin m' → Set Plane) :
    IsDust τ s = (∀ p ∈ τ, SeqOrthogonal (seqInter p.2 (s p)) (seqInter (p.1 \ p.2) (s p)) ∧
      SeqStrictlySeparated (seqInter p.2 (s p)) (seqInter (p.1 \ p.2) (s p)) ∧
      (∀ q ∈ τ, p.2 = q.2 → SeqEquiv (seqInter p.2 (s p)) (seqInter q.2 (s q))) ∧
      (∀ q ∈ τ, p.1 \ p.2 = q.1 \ q.2 →
        SeqEquiv (seqInter (p.1 \ p.2) (s p)) (seqInter (q.1 \ q.2) (s q)))) := by rfl

@[simp, grind =] theorem isDust_iff {τ : Set (Set Plane × Set Plane)} {m' : ℕ}
    {s : (Set Plane × Set Plane) → Fin m' → Set Plane} :
    IsDust τ s ↔ ∀ p ∈ τ, SeqOrthogonal (seqInter p.2 (s p)) (seqInter (p.1 \ p.2) (s p)) ∧
      SeqStrictlySeparated (seqInter p.2 (s p)) (seqInter (p.1 \ p.2) (s p)) ∧
      (∀ q ∈ τ, p.2 = q.2 → SeqEquiv (seqInter p.2 (s p)) (seqInter q.2 (s q))) ∧
      (∀ q ∈ τ, p.1 \ p.2 = q.1 \ q.2 →
        SeqEquiv (seqInter (p.1 \ p.2) (s p)) (seqInter (q.1 \ q.2) (s q))) := by rfl

theorem isAntiDust_def (τ : Set (Set Plane × Set Plane)) {m' : ℕ}
    (r : (Set Plane × Set Plane) → Fin m' → Set Plane) :
    IsAntiDust τ r = (∀ p ∈ τ, ∀ q ∈ τ, p.1 = q.1 → SeqEquiv (r p) (r q)) := by rfl

@[simp, grind =] theorem isAntiDust_iff {τ : Set (Set Plane × Set Plane)} {m' : ℕ}
    {r : (Set Plane × Set Plane) → Fin m' → Set Plane} :
    IsAntiDust τ r ↔ ∀ p ∈ τ, ∀ q ∈ τ, p.1 = q.1 → SeqEquiv (r p) (r q) := by rfl

theorem isFilling_def (τ : Set (Set Plane × Set Plane)) {m' : ℕ}
    (f : (Set Plane × Set Plane) → Fin m' → Set Plane) :
    IsFilling τ f = (∀ p ∈ τ, p.1 = seqFullUnion (f p) ∧
      (∀ q ∈ τ, p.1 \ p.2 = q.1 \ q.2 → firstEntry (f p) = firstEntry (f q)) ∧
      (∀ q ∈ τ, p.1 = q.1 → lastEntry (f p) = lastEntry (f q))) := by rfl

@[simp, grind =] theorem isFilling_iff {τ : Set (Set Plane × Set Plane)} {m' : ℕ}
    {f : (Set Plane × Set Plane) → Fin m' → Set Plane} :
    IsFilling τ f ↔ ∀ p ∈ τ, p.1 = seqFullUnion (f p) ∧
      (∀ q ∈ τ, p.1 \ p.2 = q.1 \ q.2 → firstEntry (f p) = firstEntry (f q)) ∧
      (∀ q ∈ τ, p.1 = q.1 → lastEntry (f p) = lastEntry (f q)) := by rfl

theorem isOffspringOfSouls_def (τ τ' : Set (Set Plane × Set Plane)) (m' : ℕ)
    (t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane) :
    IsOffspringOfSouls τ τ' m' t' t₁' =
      (0 < m' ∧ Even m' ∧
        (∀ p ∈ τ, ∀ k : Fin m', (t' p k, t₁' p k) ∈ τ') ∧
        (∀ p ∈ τ, IsSoulPopulation (t' p) (t₁' p)) ∧
        IsDust τ (fun p ↦ oddMask (t₁' p)) ∧
        IsAntiDust τ (fun p ↦ evenMask (t₁' p)) ∧
        IsFilling τ t') := by rfl

@[simp, grind =] theorem isOffspringOfSouls_iff {τ τ' : Set (Set Plane × Set Plane)} {m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane} :
    IsOffspringOfSouls τ τ' m' t' t₁' ↔
      0 < m' ∧ Even m' ∧
        (∀ p ∈ τ, ∀ k : Fin m', (t' p k, t₁' p k) ∈ τ') ∧
        (∀ p ∈ τ, IsSoulPopulation (t' p) (t₁' p)) ∧
        IsDust τ (fun p ↦ oddMask (t₁' p)) ∧
        IsAntiDust τ (fun p ↦ evenMask (t₁' p)) ∧
        IsFilling τ t' := by rfl

/-- Coordinate transposition $I_{xy}$ on pairs of planar sets $(t, t_1) \mapsto (I_{xy} t,
I_{xy} t_1)$. -/
noncomputable def swapXYSoul (p : Set Plane × Set Plane) : Set Plane × Set Plane :=
  (swapXY '' p.1, swapXY '' p.2)

theorem swapXYSoul_def (p : Set Plane × Set Plane) :
    swapXYSoul p = (swapXY '' p.1, swapXY '' p.2) := by rfl
@[simp] theorem swapXYSoul_fst (p : Set Plane × Set Plane) :
    (swapXYSoul p).1 = swapXY '' p.1 := by rfl
@[simp] theorem swapXYSoul_snd (p : Set Plane × Set Plane) :
    (swapXYSoul p).2 = swapXY '' p.2 := by rfl
@[simp] theorem swapXYSoul_swapXYSoul (p : Set Plane × Set Plane) :
    swapXYSoul (swapXYSoul p) = p := by
  ext <;> simp [swapXYSoul_def]

/-- Conjugating an offspring of souls on $I_{xy}(\tau)$ with values in $I_{xy}(\tau')$ by $I_{xy}$
yields an offspring of souls on $\tau$ with values in $\tau'$. -/
theorem IsOffspringOfSouls.conj_swapXY {τ τ' : Set (Set Plane × Set Plane)} {m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls (swapXYSoul '' τ) (swapXYSoul '' τ') m' t' t₁') :
    IsOffspringOfSouls τ τ' m'
      (fun p k ↦ swapXY '' t' (swapXYSoul p) k)
      (fun p k ↦ swapXY '' t₁' (swapXYSoul p) k) := by
  rcases isOffspringOfSouls_iff.mp hoff with ⟨hm'_pos, hm'_even, hmem, hpop, hdust, hanti, hfill⟩
  refine isOffspringOfSouls_iff.mpr ⟨hm'_pos, hm'_even, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp k
    obtain ⟨q, hqτ, hq_eq⟩ := hmem (swapXYSoul p) ⟨p, hp, rfl⟩ k
    have h1 : swapXY '' t' (swapXYSoul p) k = q.1 := by
      have hfst : swapXY '' q.1 = t' (swapXYSoul p) k := congrArg Prod.fst hq_eq
      rw [← hfst, image_swapXY_image_swapXY]
    have h2 : swapXY '' t₁' (swapXYSoul p) k = q.2 := by
      have hsnd : swapXY '' q.2 = t₁' (swapXYSoul p) k := congrArg Prod.snd hq_eq
      rw [← hsnd, image_swapXY_image_swapXY]
    rw [h1, h2]; exact hqτ
  · intro p hp
    exact isSoulPopulation_image_swapXY_iff.mpr (hpop (swapXYSoul p) ⟨p, hp, rfl⟩)
  · intro p hp
    have hp' : swapXYSoul p ∈ swapXYSoul '' τ := ⟨p, hp, rfl⟩
    rcases hdust (swapXYSoul p) hp' with ⟨horth, hsep, heq1, heq2⟩
    have hmask : ∀ q, oddMask (fun k ↦ swapXY '' t₁' (swapXYSoul q) k) =
        fun k ↦ swapXY '' oddMask (t₁' (swapXYSoul q)) k :=
      fun q ↦ funext (oddMask_image swapXY (t₁' (swapXYSoul q)))
    have hinter1 : ∀ q, seqInter q.2 (oddMask (fun k ↦ swapXY '' t₁' (swapXYSoul q) k)) =
        fun k ↦ swapXY '' seqInter (swapXYSoul q).2 (oddMask (t₁' (swapXYSoul q))) k := by
      intro q; rw [hmask q]; funext k
      exact (Set.image_inter swapXY_injective).symm ▸ by simp [seqInter_apply]
    have hinter2 : ∀ q, seqInter (q.1 \ q.2) (oddMask (fun k ↦ swapXY '' t₁' (swapXYSoul q) k)) =
        fun k ↦ swapXY '' seqInter ((swapXYSoul q).1 \ (swapXYSoul q).2)
          (oddMask (t₁' (swapXYSoul q))) k := by
      intro q; rw [hmask q]; funext k
      rw [seqInter_apply, seqInter_apply, swapXYSoul_fst, swapXYSoul_snd,
        ← Set.image_sdiff swapXY_injective, Set.image_inter swapXY_injective,
        image_swapXY_image_swapXY]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hinter1 p, hinter2 p, seqOrthogonal_image_of_inj]; exact horth
    · rw [hinter1 p, hinter2 p, seqStrictlySeparated_image_swapXY_iff]; exact hsep
    · intro q hq hpq
      rw [hinter1 p, hinter1 q, seqEquiv_image_of_inj swapXY_injective]
      exact heq1 (swapXYSoul q) ⟨q, hq, rfl⟩ (by simp [hpq])
    · intro q hq hpq
      rw [hinter2 p, hinter2 q, seqEquiv_image_of_inj swapXY_injective]
      exact heq2 (swapXYSoul q) ⟨q, hq, rfl⟩
        (by simp [← Set.image_sdiff swapXY_injective, hpq])
  · intro p hp q hq hpq
    have hmask : ∀ r, evenMask (fun k ↦ swapXY '' t₁' (swapXYSoul r) k) =
        fun k ↦ swapXY '' evenMask (t₁' (swapXYSoul r)) k :=
      fun r ↦ funext (evenMask_image swapXY (t₁' (swapXYSoul r)))
    dsimp only
    rw [hmask p, hmask q, seqEquiv_image_of_inj swapXY_injective]
    exact hanti (swapXYSoul p) ⟨p, hp, rfl⟩ (swapXYSoul q) ⟨q, hq, rfl⟩ (by simp [hpq])
  · intro p hp
    rcases hfill (swapXYSoul p) ⟨p, hp, rfl⟩ with ⟨hun, hfirst, hlast⟩
    refine ⟨?_, ?_, ?_⟩
    · have h1 := congrArg (swapXY '' ·) hun
      rw [swapXYSoul_fst, image_swapXY_image_swapXY] at h1
      rw [h1]; ext x; simp only [Set.mem_image, mem_seqFullUnion_iff]
      exact ⟨fun ⟨y, ⟨i, hy⟩, hyx⟩ ↦ ⟨i, y, hy, hyx⟩, fun ⟨i, y, hy, hyx⟩ ↦ ⟨y, ⟨i, hy⟩, hyx⟩⟩
    · intro q hq hpq
      rw [firstEntry_image, firstEntry_image]
      exact congrArg (swapXY '' ·) (hfirst (swapXYSoul q) ⟨q, hq, rfl⟩
        (by simp [← Set.image_sdiff swapXY_injective, hpq]))
    · intro q hq hpq
      rw [lastEntry_image, lastEntry_image]
      exact congrArg (swapXY '' ·) (hlast (swapXYSoul q) ⟨q, hq, rfl⟩ (by simp [hpq]))

end Papers.arxiv_2407_03016
