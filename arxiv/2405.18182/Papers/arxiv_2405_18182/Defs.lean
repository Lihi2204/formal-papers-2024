module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "Drawing with Distance",
   arXiv:2405.18182, https://arxiv.org/abs/2405.18182, DOI:
   https://doi.org/10.46298/lmcs-21(2:11)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.FractionalCoupling
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Card
public import TauCeti.Data.Sym.Basic

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Size Multisets, Arrangement and Frequentist Learning Channels, and Kantorovich Metric

This module formalizes fixed-size multisets `KantorovichSym K X` of cardinality $K$ over a type
$X$ (wrapping Mathlib's canonical symmetric power `Sym X K`), their multiplicity, support,
accumulation, functorial, additive, scalar-multiple, tensor-product, insertion/erasure, and
multinomial-coefficient (`coefm`) operations, the uniform arrangement channel `arr`, the
frequentist learning map `flrn`, multiset decoupling `dcplPair` and `dcpl`, and the normalized
Kantorovich metric on `KantorovichSym K X` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_18182.KantorovichSym`: fixed-size multisets of cardinality $K$ over $X$,
  with canonical equivalence `KantorovichSym.equivSym` to `Sym X K`, multiplicity
  `KantorovichSym.count`, finite support `KantorovichSym.supp`, finset power
  `KantorovichSym.finsetSym`, functorial map `KantorovichSym.map`, sum `KantorovichSym.add`,
  scalar multiple `nsmulSym`, replication `KantorovichSym.replicate`, insertion
  `KantorovichSym.cons`, erasure `KantorovichSym.erase`, tensor product `KantorovichSym.prod`,
  and multinomial fiber count `KantorovichSym.coefm`.
- `Papers.arxiv_2405_18182.acc`, `Papers.arxiv_2405_18182.arr`,
  `Papers.arxiv_2405_18182.flrn`: sequence accumulation, the uniform arrangement Markov channel,
  and frequentist learning into `OptimalTransport.FiniteProbMeasure`.
- `Papers.arxiv_2405_18182.zipProd`, `Papers.arxiv_2405_18182.dcplPair`,
  `Papers.arxiv_2405_18182.dcpl`: coordinate zipping and multiset decoupling, together with
  commuting-triangle surjectivity, coupling-fiber characterization and finiteness, and empirical
  expected-distance identity.
- `Papers.arxiv_2405_18182.symKantorovichDist`: the normalized Kantorovich distance on
  `KantorovichSym K X`, inducing `PseudoMetricSpace` and `MetricSpace` instances, equivalence and
  attainment of the multiset-coupling and sequence-alignment infima (`mltMetricEqn`,
  `exists_optimal_multiset_coupling`, `exists_optimal_aligned_seqs`), and isometry / Lipschitz /
  scaling laws (`isometry_flrn`, `lipschitzWith_flrn`, `isometry_nsmulSym`,
  `lipschitzWith_nsmulSym`, `lipschitzWith_add_sym`, `lipschitzWith_map_sym`, `lipschitzWith_acc`,
  `dist_arr`, `lipschitzWith_arr`, `dist_le_of_bind_flrn_eq_self`, `dist_le_of_bind_flrn_eq_flrn`).

## Source correspondence

Source file: `draw-isometries-journal.tex` (`arXiv:2405.18182`):
- `\label{PrelimSec}` (L649–925): `KantorovichSym`, `KantorovichSym.count`, `KantorovichSym.supp`,
  `KantorovichSym.card_eq_multichoose`, `KantorovichSym.card_eq_choose`, `acc`,
  `KantorovichSym.coefm`, `KantorovichSym.map`, `KantorovichSym.add`, `nsmulSym`,
  `KantorovichSym.prod`, `dcplPair`, `dcpl` (`\eqref{MltDecoupleDiag}`), `arr` (`\eqref{ArrEqn}`,
  `\eqref{TranspositionEqn}`), `flrn` (`\eqref{FlrnTensorEqn}`).
- `\label{MltApp}`, `\label{DecoupleLem}` (L5989–6184): `decouple_acc_zip`
  (`\eqref{DecoupleAccDiag}`), `decouple_surjective`, `decouple_preimage_eq`,
  `finite_decouple_preimage`, `expect_flrn_acc_zip`, `mltMetricEqn`.
- `\label{KantorovichMltSec}`, `\label{MltMetricDef}` (`\eqref{MltMetricEqn}`, L2484–2522):
  `symKantorovichDist`, `instPseudoMetricSpaceKantorovichSym`, `instMetricSpaceKantorovichSym`,
  `dist_eq_sInf_multiset_couplings`, `dist_eq_sInf_aligned_seqs`,
  `exists_optimal_multiset_coupling`, `exists_optimal_aligned_seqs`.
- `\label{MltMetricLem}` (L2611–2642) & `\eqref{FlrnDrawProof}` (L3211–3243): `isometry_flrn` and
  `lipschitzWith_flrn`, `isometry_nsmulSym` and
  `lipschitzWith_nsmulSym`, `lipschitzWith_add_sym`, `lipschitzWith_map_sym`,
  `lipschitzWith_acc` and `lipschitzWith_one_acc`, `dist_arr` and
  `lipschitzWith_arr`, `dist_le_of_bind_flrn_eq_self`,
  `dist_le_of_bind_flrn_eq_flrn`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_18182

public section

open OptimalTransport
open scoped BigOperators NNReal

/-! ### Fixed-size multisets `KantorovichSym K X` -/

/-- A multiset of fixed size $K$ over $X$, wrapping Mathlib's canonical symmetric power `Sym X K`
to equip it with the normalized Kantorovich metric. -/
@[ext]
structure KantorovichSym (K : ℕ) (X : Type*) where
  /-- Wrap a canonical `Sym X K` as a `KantorovichSym K X`. -/
  ofSym ::
  /-- Underlying canonical `Sym X K` of cardinality $K$. -/
  toSym : Sym X K

namespace KantorovichSym

@[simp] lemma toSym_ofSym {K : ℕ} {X : Type*} (s : Sym X K) : (ofSym s).toSym = s := by rfl
@[simp] lemma ofSym_toSym {K : ℕ} {X : Type*} (φ : KantorovichSym K X) : ofSym φ.toSym = φ := by
  rfl

/-- Canonical equivalence between `KantorovichSym K X` and `Sym X K`. -/
def equivSym (K : ℕ) (X : Type*) : KantorovichSym K X ≃ Sym X K :=
  ⟨toSym, ofSym, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma equivSym_def (K : ℕ) (X : Type*) :
    equivSym K X = ⟨toSym, ofSym, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl
@[simp, grind =] lemma equivSym_apply (K : ℕ) (X : Type*) (φ : KantorovichSym K X) :
    equivSym K X φ = φ.toSym := by rfl
@[simp, grind =] lemma equivSym_symm_apply (K : ℕ) (X : Type*) (s : Sym X K) :
    (equivSym K X).symm s = ofSym s := by rfl

/-- Decidable equality on `KantorovichSym K X` inherited from `Sym X K`. -/
instance instDecidableEq {K : ℕ} {X : Type*} [DecidableEq X] :
    DecidableEq (KantorovichSym K X) := (equivSym K X).decidableEq

/-- Finiteness of `KantorovichSym K X` over a finite base type $X$. -/
instance instFinite {K : ℕ} {X : Type*} [Finite X] : Finite (KantorovichSym K X) :=
  Finite.of_equiv (Sym X K) (equivSym K X).symm

/-- `Fintype` instance on `KantorovichSym K X` over a decidably finite base type $X$. -/
instance instFintype {K : ℕ} {X : Type*} [DecidableEq X] [Fintype X] :
    Fintype (KantorovichSym K X) := Fintype.ofEquiv (Sym X K) (equivSym K X).symm

/-- Unique inhabitant of `KantorovichSym 0 X` over any type $X$. -/
instance instUniqueZero {X : Type*} : Unique (KantorovichSym 0 X) := (equivSym 0 X).unique

/-- Default inhabitant of `KantorovichSym K X` from `[Inhabited X]`. -/
instance instInhabited {K : ℕ} {X : Type*} [Inhabited X] : Inhabited (KantorovichSym K X) :=
  ⟨ofSym default⟩

/-- Nonemptiness of `KantorovichSym K X` from `[Nonempty X]`. -/
instance instNonempty {K : ℕ} {X : Type*} [Nonempty X] : Nonempty (KantorovichSym K X) :=
  Nonempty.map (fun x ↦ ofSym (Sym.replicate K x)) ‹Nonempty X›

/-- Subsingleton instance on `KantorovichSym K X` when $X$ is a subsingleton. -/
instance instSubsingleton {K : ℕ} {X : Type*} [Subsingleton X] :
    Subsingleton (KantorovichSym K X) := (equivSym K X).subsingleton

/-- Multichoose cardinality formula for `KantorovichSym K X` over a finite type $X$. -/
theorem card_eq_multichoose {K : ℕ} {X : Type*} [DecidableEq X] [Fintype X] :
    Fintype.card (KantorovichSym K X) = Nat.multichoose (Fintype.card X) K := by
  rw [Fintype.card_congr (equivSym K X), Sym.card_sym_eq_multichoose]

/-- Binomial stars-and-bars cardinality formula for `KantorovichSym K X` over a finite type $X$. -/
theorem card_eq_choose {K : ℕ} {X : Type*} [DecidableEq X] [Fintype X] :
    Fintype.card (KantorovichSym K X) = (Fintype.card X + K - 1).choose K := by
  rw [Fintype.card_congr (equivSym K X), Sym.card_sym_eq_choose]

/-- Finitely supported multiplicity function $X \to_0 \mathbb{N}$ of a fixed-size multiset,
defined without requiring `[DecidableEq X]`. -/
noncomputable def toFinsupp {K : ℕ} {X : Type*} (φ : KantorovichSym K X) : X →₀ ℕ :=
  @Multiset.toFinsupp X (Classical.decEq X) (φ.toSym : Multiset X)

lemma toFinsupp_eq_multiset_toFinsupp {K : ℕ} {X : Type*} [DecidableEq X]
    (φ : KantorovichSym K X) : φ.toFinsupp = (φ.toSym : Multiset X).toFinsupp := by
  obtain rfl := Subsingleton.elim (Classical.decEq X) ‹DecidableEq X›; rfl

@[simp] lemma toMultiset_toFinsupp {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    Finsupp.toMultiset φ.toFinsupp = (φ.toSym : Multiset X) := by
  classical
  rw [toFinsupp_eq_multiset_toFinsupp, Multiset.toFinsupp_toMultiset]

/-- Multiplicity $\varphi(x) \in \mathbb{N}$ of $x \in X$ in $\varphi$. -/
noncomputable def count {K : ℕ} {X : Type*} (φ : KantorovichSym K X) (x : X) : ℕ :=
  φ.toFinsupp x

lemma count_def {K : ℕ} {X : Type*} (φ : KantorovichSym K X) (x : X) :
    φ.count x = φ.toFinsupp x := by rfl
@[simp, grind =] lemma toFinsupp_apply {K : ℕ} {X : Type*} (φ : KantorovichSym K X) (x : X) :
    φ.toFinsupp x = φ.count x := by rfl

lemma count_eq_multiset_count {K : ℕ} {X : Type*} [DecidableEq X]
    (φ : KantorovichSym K X) (x : X) : φ.count x = (φ.toSym : Multiset X).count x := by
  rw [count_def, toFinsupp_eq_multiset_toFinsupp, Multiset.toFinsupp_apply]

@[simp] lemma multiset_count_toSym {K : ℕ} {X : Type*} [DecidableEq X]
    (φ : KantorovichSym K X) (x : X) : (φ.toSym : Multiset X).count x = φ.count x :=
  (count_eq_multiset_count φ x).symm

/-- Finite support $\mathrm{supp}(\varphi) = \{x \in X \mid \varphi(x) > 0\}$ of $\varphi$. -/
noncomputable def supp {K : ℕ} {X : Type*} (φ : KantorovichSym K X) : Finset X :=
  φ.toFinsupp.support

lemma supp_def {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    φ.supp = φ.toFinsupp.support := by rfl

lemma supp_eq_toFinset {K : ℕ} {X : Type*} [DecidableEq X] (φ : KantorovichSym K X) :
    φ.supp = (φ.toSym : Multiset X).toFinset := by
  rw [supp_def, toFinsupp_eq_multiset_toFinsupp, Multiset.toFinsupp_support]

@[simp] lemma multiset_toFinset_toSym {K : ℕ} {X : Type*} [DecidableEq X]
    (φ : KantorovichSym K X) : (φ.toSym : Multiset X).toFinset = φ.supp :=
  (supp_eq_toFinset φ).symm

@[simp, grind =] lemma mem_supp_iff {K : ℕ} {X : Type*} (φ : KantorovichSym K X) (x : X) :
    x ∈ φ.supp ↔ 0 < φ.count x := by
  rw [supp_def, Finsupp.mem_support_iff, count_def, Nat.pos_iff_ne_zero]

lemma notMem_supp_iff {K : ℕ} {X : Type*} (φ : KantorovichSym K X) (x : X) :
    x ∉ φ.supp ↔ φ.count x = 0 := by
  rw [supp_def, Finsupp.notMem_support_iff, count_def]

lemma mem_supp_iff_mem_toSym {K : ℕ} {X : Type*} (φ : KantorovichSym K X) (x : X) :
    x ∈ φ.supp ↔ x ∈ φ.toSym := by
  classical
  rw [supp_eq_toFinset, Multiset.mem_toFinset, Sym.mem_coe]

/-- Finset of all size-$K$ multisets supported in a given `s : Finset X`. -/
def finsetSym {X : Type*} [DecidableEq X] (K : ℕ) (s : Finset X) :
    Finset (KantorovichSym K X) :=
  (s.sym K).map (equivSym K X).symm.toEmbedding

@[simp, grind =] lemma mem_finsetSym_iff {X : Type*} [DecidableEq X] {K : ℕ} {s : Finset X}
    {φ : KantorovichSym K X} : φ ∈ finsetSym K s ↔ φ.supp ⊆ s := by
  rw [finsetSym, Finset.mem_map_equiv, Equiv.symm_symm, equivSym_apply, Finset.mem_sym_iff]
  exact ⟨fun h x hx ↦ h x ((φ.mem_supp_iff_mem_toSym x).1 hx),
    fun h x hx ↦ h ((φ.mem_supp_iff_mem_toSym x).2 hx)⟩

/-- The multiplicities of $\varphi : \mathrm{KantorovichSym}\,K\,X$ over its support sum to $K$. -/
@[simp]
theorem sum_count_supp {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    ∑ x ∈ φ.supp, φ.count x = K := by
  classical
  have h := Multiset.toFinsupp_sum_eq (φ.toSym : Multiset X)
  rw [Sym.card_coe, ← toFinsupp_eq_multiset_toFinsupp] at h
  exact h

/-- Summing `φ.count` over any finite superset $s \supseteq \mathrm{supp}(\varphi)$ yields $K$. -/
theorem sum_count_of_supp_subset {K : ℕ} {X : Type*} (φ : KantorovichSym K X)
    {s : Finset X} (hs : φ.supp ⊆ s) : ∑ x ∈ s, φ.count x = K := by
  rw [← Finset.sum_subset hs (fun x _ hx ↦ (notMem_supp_iff φ x).1 hx), sum_count_supp]

/-- Every element multiplicity in $\varphi : \mathrm{KantorovichSym}\,K\,X$ is at most $K$. -/
theorem count_le {K : ℕ} {X : Type*} (φ : KantorovichSym K X) (x : X) : φ.count x ≤ K := by
  by_cases hx : x ∈ φ.supp
  · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx).trans_eq φ.sum_count_supp
  · simp [(notMem_supp_iff φ x).1 hx]

/-- Two multisets in `KantorovichSym K X` are equal when all pointwise multiplicities agree. -/
theorem ext_count {K : ℕ} {X : Type*} {φ ψ : KantorovichSym K X}
    (h : ∀ x, φ.count x = ψ.count x) : φ = ψ := by
  classical
  ext1; apply Sym.coe_injective; apply Multiset.toFinsupp.injective; ext x
  simpa [← toFinsupp_eq_multiset_toFinsupp] using h x

/-- For $K > 0$, the support of every $\varphi : \mathrm{KantorovichSym}\,K\,X$ is nonempty. -/
theorem supp_nonempty {K : ℕ} [NeZero K] {X : Type*} (φ : KantorovichSym K X) :
    φ.supp.Nonempty := by
  by_contra hemp
  have h := φ.sum_count_supp
  rw [Finset.not_nonempty_iff_eq_empty.1 hemp, Finset.sum_empty] at h
  exact NeZero.ne K h.symm

@[simp] lemma count_zero {X : Type*} (φ : KantorovichSym 0 X) (x : X) : φ.count x = 0 :=
  Nat.eq_zero_of_le_zero (φ.count_le x)
@[simp] lemma supp_zero {X : Type*} (φ : KantorovichSym 0 X) : φ.supp = ∅ := by ext x; simp

end KantorovichSym

/-- Accumulation map turning an ordered $K$-tuple $u \in X^K$ into a multiset of size $K$. -/
def acc (K : ℕ) {X : Type*} (u : PiLp 1 (fun _ : Fin K ↦ X)) : KantorovichSym K X :=
  KantorovichSym.ofSym (Sym.ofFn (fun i ↦ u i))

lemma acc_def (K : ℕ) {X : Type*} (u : PiLp 1 (fun _ : Fin K ↦ X)) :
    acc K u = KantorovichSym.ofSym (Sym.ofFn (fun i ↦ u i)) := by rfl
@[simp, grind =] lemma toSym_acc (K : ℕ) {X : Type*} (u : PiLp 1 (fun _ : Fin K ↦ X)) :
    (acc K u).toSym = Sym.ofFn (fun i ↦ u i) := by rfl

/-- Surjectivity of `acc K`: every size-$K$ multiset has an ordered representative. -/
theorem acc_surjective (K : ℕ) (X : Type*) : Function.Surjective (acc K (X := X)) := fun φ ↦ by
  obtain ⟨f, hf⟩ := Sym.ofFn_surjective φ.toSym
  exact ⟨WithLp.toLp 1 f, KantorovichSym.ext hf⟩

/-- Coordinate permutation leaves `acc K` invariant. -/
@[simp]
theorem acc_comp_perm (K : ℕ) {X : Type*} (u : PiLp 1 (fun _ : Fin K ↦ X))
    (σ : Equiv.Perm (Fin K)) : acc K (WithLp.toLp 1 (fun i ↦ u (σ i))) = acc K u :=
  KantorovichSym.ext (Sym.ofFn_comp_perm σ (fun i ↦ u i))

/-- Two $K$-tuples accumulate to the same multiset if and only if they differ by a coordinate
permutation of `Fin K`. -/
theorem acc_eq_acc_iff {K : ℕ} {X : Type*} {u v : PiLp 1 (fun _ : Fin K ↦ X)} :
    acc K u = acc K v ↔ ∃ σ : Equiv.Perm (Fin K), WithLp.toLp 1 (fun i ↦ u (σ i)) = v := by
  rw [KantorovichSym.ext_iff, toSym_acc, toSym_acc, Sym.ofFn_eq_ofFn_iff]
  exact exists_congr fun σ ↦ ⟨fun h ↦ by ext i; exact congr_fun h i,
    fun h ↦ funext fun i ↦ congr_fun (congrArg WithLp.ofLp h) i⟩

@[simp] theorem count_acc (K : ℕ) {X : Type*} [DecidableEq X]
    (u : PiLp 1 (fun _ : Fin K ↦ X)) (x : X) :
    (acc K u).count x = (Finset.univ.filter (fun i : Fin K ↦ u i = x)).card := by
  rw [KantorovichSym.count_eq_multiset_count, toSym_acc, Sym.count_coe_ofFn]

@[simp] theorem supp_acc (K : ℕ) {X : Type*} [DecidableEq X] (u : PiLp 1 (fun _ : Fin K ↦ X)) :
    (acc K u).supp = Finset.univ.image (fun i : Fin K ↦ u i) := by
  ext x; rw [KantorovichSym.mem_supp_iff_mem_toSym, toSym_acc, Sym.mem_ofFn]; simp

namespace KantorovichSym

/-- Functorial pushforward $\mathcal{M}[K](f)(\varphi)$ along $f : X \to Y$. -/
def map {K : ℕ} {X Y : Type*} (f : X → Y) (φ : KantorovichSym K X) : KantorovichSym K Y :=
  ofSym (Sym.map f φ.toSym)

lemma map_def {K : ℕ} {X Y : Type*} (f : X → Y) (φ : KantorovichSym K X) :
    φ.map f = ofSym (Sym.map f φ.toSym) := by rfl
@[simp, grind =] lemma toSym_map {K : ℕ} {X Y : Type*} (f : X → Y) (φ : KantorovichSym K X) :
    (φ.map f).toSym = Sym.map f φ.toSym := by rfl
@[simp] theorem map_id {K : ℕ} {X : Type*} (φ : KantorovichSym K X) : φ.map id = φ :=
  KantorovichSym.ext (Sym.map_id' φ.toSym)
theorem map_comp {K : ℕ} {X Y Z : Type*} (g : Y → Z) (f : X → Y) (φ : KantorovichSym K X) :
    (φ.map f).map g = φ.map (g ∘ f) := KantorovichSym.ext (Sym.map_map g f φ.toSym)
theorem map_congr {K : ℕ} {X Y : Type*} {f g : X → Y} {φ : KantorovichSym K X}
    (h : ∀ x ∈ φ.supp, f x = g x) : φ.map f = φ.map g :=
  KantorovichSym.ext (Sym.map_congr fun x hx ↦ h x ((φ.mem_supp_iff_mem_toSym x).2 hx))
@[simp] theorem map_acc (K : ℕ) {X Y : Type*} (f : X → Y) (u : PiLp 1 (fun _ : Fin K ↦ X)) :
    (acc K u).map f = acc K (WithLp.toLp 1 (fun i ↦ f (u i))) :=
  KantorovichSym.ext (Sym.map_ofFn f (fun i ↦ u i))

lemma toFinsupp_map {K : ℕ} {X Y : Type*} (f : X → Y) (φ : KantorovichSym K X) :
    (φ.map f).toFinsupp = Finsupp.mapDomain f φ.toFinsupp := by
  have h : Finsupp.toMultiset (φ.map f).toFinsupp =
      Finsupp.toMultiset (Finsupp.mapDomain f φ.toFinsupp) := by
    rw [toMultiset_toFinsupp, toSym_map, Sym.coe_map, ← φ.toMultiset_toFinsupp,
      Finsupp.toMultiset_map]
  have hinj := @Finsupp.toMultiset_toFinsupp Y (Classical.decEq Y)
  rw [← hinj (φ.map f).toFinsupp, h, hinj]

@[simp, grind =] theorem count_map {K : ℕ} {X Y : Type*} [DecidableEq Y] (f : X → Y)
    (φ : KantorovichSym K X) (y : Y) :
    (φ.map f).count y = ∑ x ∈ φ.supp with f x = y, φ.count x := by
  rw [count_def, toFinsupp_map, Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply,
    Finset.sum_filter, supp_def]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Finsupp.single_apply, count_def]

@[simp] theorem supp_map {K : ℕ} {X Y : Type*} [DecidableEq Y] (f : X → Y)
    (φ : KantorovichSym K X) : (φ.map f).supp = φ.supp.image f := by
  classical
  rw [supp_eq_toFinset, supp_eq_toFinset, toSym_map, Sym.coe_map, Multiset.toFinset_map]

/-- Sum $\varphi + \psi : \mathrm{KantorovichSym}\,(K + L)\,X$ of two fixed-size multisets. -/
def add {K L : ℕ} {X : Type*} (φ : KantorovichSym K X) (ψ : KantorovichSym L X) :
    KantorovichSym (K + L) X := ofSym (φ.toSym.append ψ.toSym)

lemma add_def {K L : ℕ} {X : Type*} (φ : KantorovichSym K X) (ψ : KantorovichSym L X) :
    φ.add ψ = ofSym (φ.toSym.append ψ.toSym) := by rfl
@[simp, grind =] lemma toSym_add {K L : ℕ} {X : Type*} (φ : KantorovichSym K X)
    (ψ : KantorovichSym L X) : (φ.add ψ).toSym = φ.toSym.append ψ.toSym := by rfl

lemma toFinsupp_add {K L : ℕ} {X : Type*} (φ : KantorovichSym K X) (ψ : KantorovichSym L X) :
    (φ.add ψ).toFinsupp = φ.toFinsupp + ψ.toFinsupp := by
  classical
  rw [toFinsupp_eq_multiset_toFinsupp, toFinsupp_eq_multiset_toFinsupp,
    toFinsupp_eq_multiset_toFinsupp, toSym_add, Sym.coe_append, Multiset.toFinsupp_add]

@[simp, grind =] theorem count_add {K L : ℕ} {X : Type*} (φ : KantorovichSym K X)
    (ψ : KantorovichSym L X) (x : X) : (φ.add ψ).count x = φ.count x + ψ.count x := by
  rw [count_def, toFinsupp_add, Finsupp.add_apply, count_def, count_def]

@[simp] theorem supp_add {K L : ℕ} {X : Type*} [DecidableEq X]
    (φ : KantorovichSym K X) (ψ : KantorovichSym L X) : (φ.add ψ).supp = φ.supp ∪ ψ.supp := by
  ext x; simp [Nat.pos_iff_ne_zero]

@[simp] theorem map_add {K L : ℕ} {X Y : Type*} (f : X → Y)
    (φ : KantorovichSym K X) (ψ : KantorovichSym L X) :
    (φ.add ψ).map f = (φ.map f).add (ψ.map f) :=
  KantorovichSym.ext (Sym.map_append f φ.toSym ψ.toSym)

@[simp] theorem add_acc_append {K L : ℕ} {X : Type*}
    (u : PiLp 1 (fun _ : Fin K ↦ X)) (v : PiLp 1 (fun _ : Fin L ↦ X)) :
    (acc K u).add (acc L v) = acc (K + L) (WithLp.toLp 1 (Fin.append u v)) :=
  KantorovichSym.ext (Sym.ofFn_fin_append (fun i ↦ u i) (fun j ↦ v j)).symm

end KantorovichSym

/-- Scalar multiple $n \cdot \varphi : \mathrm{KantorovichSym}\,(n \cdot K)\,X$ scaling all
multiplicities of $\varphi$ by $n \in \mathbb{N}$. -/
def nsmulSym (n : ℕ) {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    KantorovichSym (n * K) X :=
  KantorovichSym.ofSym ⟨n • (φ.toSym : Multiset X), by rw [Multiset.card_nsmul, Sym.card_coe]⟩

lemma coe_toSym_nsmulSym (n : ℕ) {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    ((nsmulSym n φ).toSym : Multiset X) = n • (φ.toSym : Multiset X) := by rfl

lemma toFinsupp_nsmulSym (n : ℕ) {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    (nsmulSym n φ).toFinsupp = n • φ.toFinsupp := by
  classical
  rw [KantorovichSym.toFinsupp_eq_multiset_toFinsupp,
    KantorovichSym.toFinsupp_eq_multiset_toFinsupp, coe_toSym_nsmulSym, map_nsmul]

@[simp, grind =] theorem count_nsmulSym (n : ℕ) {K : ℕ} {X : Type*} (φ : KantorovichSym K X)
    (x : X) : (nsmulSym n φ).count x = n * φ.count x := by
  rw [KantorovichSym.count_def, toFinsupp_nsmulSym, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    KantorovichSym.count_def]

@[simp] theorem supp_nsmulSym {n : ℕ} (hn : n ≠ 0) {K : ℕ} {X : Type*}
    (φ : KantorovichSym K X) : (nsmulSym n φ).supp = φ.supp := by
  ext x; simp [Nat.pos_iff_ne_zero, hn]

@[simp] theorem map_nsmulSym (n : ℕ) {K : ℕ} {X Y : Type*} (f : X → Y) (φ : KantorovichSym K X) :
    (nsmulSym n φ).map f = nsmulSym n (φ.map f) := by
  apply KantorovichSym.ext; apply Sym.coe_injective; simp [nsmulSym, Multiset.map_nsmul]

namespace KantorovichSym

/-- Constant multiset $K|x\rangle$ of size $K$ concentrated at $x \in X$. -/
def replicate (K : ℕ) {X : Type*} (x : X) : KantorovichSym K X := ofSym (Sym.replicate K x)

lemma replicate_def (K : ℕ) {X : Type*} (x : X) :
    replicate K x = ofSym (Sym.replicate K x) := by rfl
@[simp, grind =] lemma toSym_replicate (K : ℕ) {X : Type*} (x : X) :
    (replicate K x).toSym = Sym.replicate K x := by rfl

@[simp, grind =] theorem count_replicate {X : Type*} [DecidableEq X] (K : ℕ) (x y : X) :
    (replicate K x).count y = if y = x then K else 0 := by
  rw [count_eq_multiset_count, toSym_replicate, Sym.coe_replicate, Multiset.count_replicate]
  simp [eq_comm]

@[simp] theorem supp_replicate (K : ℕ) [NeZero K] {X : Type*} (x : X) :
    (replicate K x).supp = {x} := by
  classical
  ext y; rw [mem_supp_iff, count_replicate, Finset.mem_singleton]
  split_ifs with h <;> simp [h, NeZero.pos K]

@[simp] theorem map_replicate (K : ℕ) {X Y : Type*} (f : X → Y) (x : X) :
    (replicate K x).map f = replicate K (f x) := by
  ext1; apply Sym.coe_injective; simp [Sym.coe_replicate]

/-- Adjoining a single element $x \in X$ to $\varphi : \mathrm{KantorovichSym}\,K\,X$. -/
def cons {K : ℕ} {X : Type*} (x : X) (φ : KantorovichSym K X) : KantorovichSym (K + 1) X :=
  ofSym (x ::ₛ φ.toSym)

lemma cons_def {K : ℕ} {X : Type*} (x : X) (φ : KantorovichSym K X) :
    cons x φ = ofSym (x ::ₛ φ.toSym) := by rfl
@[simp, grind =] lemma toSym_cons {K : ℕ} {X : Type*} (x : X) (φ : KantorovichSym K X) :
    (cons x φ).toSym = x ::ₛ φ.toSym := by rfl

@[simp, grind =] theorem count_cons {K : ℕ} {X : Type*} [DecidableEq X] (x : X)
    (φ : KantorovichSym K X) (y : X) :
    (cons x φ).count y = φ.count y + if y = x then 1 else 0 := by
  rw [count_eq_multiset_count, count_eq_multiset_count, toSym_cons, Sym.coe_cons,
    Multiset.count_cons]

theorem mem_supp_cons_self {K : ℕ} {X : Type*} (x : X) (φ : KantorovichSym K X) :
    x ∈ (cons x φ).supp := by
  rw [mem_supp_iff_mem_toSym, toSym_cons]; exact Sym.mem_cons_self x φ.toSym

@[simp] theorem supp_cons {K : ℕ} {X : Type*} [DecidableEq X] (x : X) (φ : KantorovichSym K X) :
    (cons x φ).supp = insert x φ.supp := by
  ext y; simp only [mem_supp_iff, count_cons, Finset.mem_insert]
  by_cases hyx : y = x <;> simp [hyx]

@[simp] theorem map_cons {K : ℕ} {X Y : Type*} (f : X → Y) (x : X) (φ : KantorovichSym K X) :
    (cons x φ).map f = cons (f x) (φ.map f) :=
  KantorovichSym.ext (Sym.map_cons f x φ.toSym)

/-- Removing one copy of $x \in \mathrm{supp}(\varphi)$ from
$\varphi : \mathrm{KantorovichSym}\,(K + 1)\,X$. -/
noncomputable def erase {K : ℕ} {X : Type*} (φ : KantorovichSym (K + 1) X) (x : X)
    (hx : x ∈ φ.supp) : KantorovichSym K X :=
  ofSym (@Sym.erase X K (Classical.decEq X) φ.toSym x ((φ.mem_supp_iff_mem_toSym x).1 hx))

lemma toSym_erase {K : ℕ} {X : Type*} [DecidableEq X] (φ : KantorovichSym (K + 1) X) (x : X)
    (hx : x ∈ φ.supp) :
    (φ.erase x hx).toSym = φ.toSym.erase x ((φ.mem_supp_iff_mem_toSym x).1 hx) := by
  obtain rfl := Subsingleton.elim (Classical.decEq X) ‹DecidableEq X›; rfl

@[simp] theorem cons_erase {K : ℕ} {X : Type*} (φ : KantorovichSym (K + 1) X) (x : X)
    (hx : x ∈ φ.supp) : cons x (φ.erase x hx) = φ := by
  classical
  ext1; rw [toSym_cons, toSym_erase]; exact Sym.cons_erase ((φ.mem_supp_iff_mem_toSym x).1 hx)

@[simp] theorem erase_cons {K : ℕ} {X : Type*} (x : X) (φ : KantorovichSym K X)
    (hx : x ∈ (cons x φ).supp := mem_supp_cons_self x φ) : (cons x φ).erase x hx = φ := by
  have h := congrArg KantorovichSym.toSym (cons_erase (cons x φ) x hx)
  exact KantorovichSym.ext ((Sym.cons_inj_right x _ _).1 h)

@[simp, grind =] theorem count_erase {K : ℕ} {X : Type*} [DecidableEq X]
    (φ : KantorovichSym (K + 1) X) (x : X) (hx : x ∈ φ.supp) (y : X) :
    (φ.erase x hx).count y = φ.count y - if y = x then 1 else 0 := by
  rw [count_eq_multiset_count, count_eq_multiset_count, toSym_erase, Sym.coe_erase]
  by_cases hyx : y = x
  · subst hyx; simp [Multiset.count_erase_self]
  · simp [hyx, Multiset.count_erase_of_ne hyx]

/-- Tensor product $\varphi \otimes \psi : \mathrm{KantorovichSym}\,(K \cdot L)\,(X \times Y)$. -/
def prod {K L : ℕ} {X Y : Type*} (φ : KantorovichSym K X) (ψ : KantorovichSym L Y) :
    KantorovichSym (K * L) (X × Y) :=
  ofSym ⟨(φ.toSym : Multiset X) ×ˢ (ψ.toSym : Multiset Y), by
    rw [Multiset.card_product, Sym.card_coe, Sym.card_coe]⟩

private lemma multiset_count_product {A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Multiset A) (t : Multiset B) (a : A) (b : B) :
    (s ×ˢ t).count (a, b) = s.count a * t.count b := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a' s ih =>
    rw [Multiset.cons_product, Multiset.count_add, ih, Multiset.count_cons]
    by_cases ha : a = a'
    · subst ha
      have hmap := Multiset.count_map_eq_count' (Prod.mk a) t (fun _ _ h ↦ (Prod.mk.inj h).2) b
      simp only [↓reduceIte, hmap]; ring
    · have hnot : (a, b) ∉ t.map (Prod.mk a') := by simp [Ne.symm ha]
      rw [Multiset.count_eq_zero.2 hnot]; simp [ha]

@[simp, grind =] theorem count_prod {K L : ℕ} {X Y : Type*} (φ : KantorovichSym K X)
    (ψ : KantorovichSym L Y) (p : X × Y) : (φ.prod ψ).count p = φ.count p.1 * ψ.count p.2 := by
  classical
  rw [count_eq_multiset_count, count_eq_multiset_count, count_eq_multiset_count]
  exact multiset_count_product (φ.toSym : Multiset X) (ψ.toSym : Multiset Y) p.1 p.2

@[simp] theorem supp_prod {K L : ℕ} {X Y : Type*} (φ : KantorovichSym K X)
    (ψ : KantorovichSym L Y) : (φ.prod ψ).supp = φ.supp ×ˢ ψ.supp := by ext ⟨x, y⟩; simp

/-- Multinomial coefficient $(\varphi) = K! / \prod_{x \in \mathrm{supp}(\varphi)} \varphi(x)!$
counting ordered $K$-tuples accumulating to $\varphi$. -/
noncomputable def coefm {K : ℕ} {X : Type*} (φ : KantorovichSym K X) : ℕ :=
  K.factorial / ∏ x ∈ φ.supp, (φ.count x).factorial

lemma coefm_def {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    φ.coefm = K.factorial / ∏ x ∈ φ.supp, (φ.count x).factorial := by rfl

private lemma coefm_eq_multinomial {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    φ.coefm = Nat.multinomial φ.supp φ.count := by
  rw [coefm_def, Nat.multinomial, φ.sum_count_supp]

/-- Exact factorial division identity $(\prod_x \varphi(x)!) \cdot (\varphi) = K!$. -/
theorem prod_factorial_mul_coefm {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    (∏ x ∈ φ.supp, (φ.count x).factorial) * φ.coefm = K.factorial := by
  rw [coefm_eq_multinomial, Nat.multinomial_spec, φ.sum_count_supp]

/-- Strict positivity $0 < (\varphi)$ of the multinomial coefficient. -/
theorem coefm_pos {K : ℕ} {X : Type*} (φ : KantorovichSym K X) : 0 < φ.coefm := by
  rw [coefm_eq_multinomial]; exact Nat.multinomial_pos φ.supp φ.count

end KantorovichSym

/-! ### Arrangement channel `arr`, frequentist learning `flrn`, and decoupling `dcpl` -/

private lemma card_perm_eq_prod_count_factorial {K : ℕ} {X : Type*}
    {φ : KantorovichSym K X} {u v : PiLp 1 (fun _ : Fin K ↦ X)}
    (hu : acc K u = φ) (hv : acc K v = φ) [DecidableEq X] :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) ↦
      WithLp.toLp 1 (fun i ↦ u (σ i)) = v)).card = ∏ x ∈ φ.supp, (φ.count x).factorial := by
  let f : Fin K → φ.supp := fun i ↦
    ⟨u i, hu ▸ (supp_acc K u ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  let g : Fin K → φ.supp := fun i ↦
    ⟨v i, hv ▸ (supp_acc K v ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  have hcond : ∀ σ : Equiv.Perm (Fin K),
      (WithLp.toLp 1 (fun i ↦ u (σ i)) = v) ↔ (∀ j, f (σ j) = g j) := fun σ ↦
    ⟨fun h j ↦ Subtype.ext (congr_fun (congrArg WithLp.ofLp h) j),
      fun h ↦ by ext j; exact congrArg Subtype.val (h j)⟩
  let E : { σ : Equiv.Perm (Fin K) // ∀ j, f (σ j) = g j } ≃
      (∀ c : φ.supp, { j : Fin K // g j = c } ≃ { i : Fin K // f i = c }) :=
    { toFun := fun ⟨σ, hσ⟩ c ↦
        { toFun := fun ⟨j, hj⟩ ↦ ⟨σ j, by rw [hσ j, hj]⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by
            have h := hσ (σ.symm i); rw [σ.apply_symm_apply] at h; rw [← h, hi]⟩
          left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (σ.symm_apply_apply j)
          right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (σ.apply_symm_apply i) }
      invFun := fun e ↦ ⟨Equiv.ofFiberEquiv e, fun j ↦ Equiv.ofFiberEquiv_map e j⟩
      left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
      right_inv := fun e ↦ funext fun c ↦ Equiv.ext fun ⟨j, hj⟩ ↦ by subst hj; rfl }
  have hcard_sub :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) ↦
        WithLp.toLp 1 (fun i ↦ u (σ i)) = v)).card =
          Fintype.card { σ : Equiv.Perm (Fin K) // ∀ j, f (σ j) = g j } := by
    rw [← Fintype.card_subtype]; exact Fintype.card_congr (Equiv.subtypeEquivRight hcond)
  have hfiber : ∀ c : φ.supp,
      Fintype.card ({ j : Fin K // g j = c } ≃ { i : Fin K // f i = c }) =
        (φ.count c.1).factorial := fun c ↦ by
    have hcu : φ.count c.1 = (acc K u).count c.1 := by rw [hu]
    have hcv : φ.count c.1 = (acc K v).count c.1 := by rw [hv]
    have hcf : Fintype.card { i : Fin K // f i = c } = φ.count c.1 := by
      rw [hcu, count_acc, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)
    have hcg : Fintype.card { j : Fin K // g j = c } = φ.count c.1 := by
      rw [hcv, count_acc, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff)
    rw [Fintype.card_congr (Equiv.equivCongr
      (Fintype.equivFinOfCardEq hcg) (Fintype.equivFinOfCardEq hcf)),
      Fintype.card_perm, Fintype.card_fin]
  rw [hcard_sub, Fintype.card_congr E, Fintype.card_pi]
  simp_rw [hfiber]
  exact Finset.prod_coe_sort φ.supp (fun x ↦ (φ.count x).factorial)

/-- `FiniteProbMeasure.permChannel` is constant along the fibers of `acc K`. -/
theorem permChannel_eq_of_acc_eq {K : ℕ} {X : Type*}
    {u₁ u₂ : PiLp 1 (fun _ : Fin K ↦ X)} (h : acc K u₁ = acc K u₂) :
    FiniteProbMeasure.permChannel X K u₁ = FiniteProbMeasure.permChannel X K u₂ := by
  classical
  ext v
  rw [FiniteProbMeasure.permChannel_apply, FiniteProbMeasure.permChannel_apply]
  by_cases hv : acc K v = acc K u₁
  · rw [card_perm_eq_prod_count_factorial rfl hv, card_perm_eq_prod_count_factorial h.symm hv]
  · have hemp₁ : (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) ↦
        WithLp.toLp 1 (fun i ↦ u₁ (σ i)) = v)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun σ _ hσ ↦ hv (hσ ▸ acc_comp_perm K u₁ σ)
    have hemp₂ : (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) ↦
        WithLp.toLp 1 (fun i ↦ u₂ (σ i)) = v)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun σ _ hσ ↦ hv (h ▸ (hσ ▸ acc_comp_perm K u₂ σ))
    simp [hemp₁, hemp₂]

/-- Uniform arrangement channel mapping $\varphi : \mathrm{KantorovichSym}\,K\,X$ to the uniform
probability distribution over all $K$-tuples $u \in X^K$ with $\mathrm{acc}(u) = \varphi$. -/
noncomputable def arr {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    FiniteProbMeasure (PiLp 1 (fun _ : Fin K ↦ X)) :=
  FiniteProbMeasure.permChannel X K (acc_surjective K X φ).choose

/-- Composing `arr` after `acc K` equals `FiniteProbMeasure.permChannel X K`. -/
@[simp]
theorem arr_acc {K : ℕ} {X : Type*} (u : PiLp 1 (fun _ : Fin K ↦ X)) :
    arr (acc K u) = FiniteProbMeasure.permChannel X K u :=
  permChannel_eq_of_acc_eq (acc_surjective K X (acc K u)).choose_spec

/-- Kleisli composition of deterministic `acc K` followed by `arr` equals
`FiniteProbMeasure.permChannel`. -/
theorem kleisliComp_acc_arr (K : ℕ) (X : Type*) :
    FiniteProbMeasure.kleisliComp (FiniteProbMeasure.detChannel (acc K (X := X))) arr =
      FiniteProbMeasure.permChannel X K := by
  ext u v; simp [arr_acc]

/-- Pointwise evaluation of `arr φ` in terms of factorials of multiplicities. -/
theorem arr_apply_factorial {K : ℕ} {X : Type*} [DecidableEq X]
    (φ : KantorovichSym K X) (v : PiLp 1 (fun _ : Fin K ↦ X)) :
    (arr φ).toFun v = if acc K v = φ then
        ((∏ x ∈ φ.supp, (φ.count x).factorial : ℕ) : ℝ) / (K.factorial : ℝ) else 0 := by
  obtain ⟨u, rfl⟩ := acc_surjective K X φ
  rw [arr_acc, FiniteProbMeasure.permChannel_apply, Fintype.card_perm, Fintype.card_fin]
  split_ifs with hv
  · rw [card_perm_eq_prod_count_factorial rfl hv]
  · have hemp : (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) ↦
        WithLp.toLp 1 (fun i ↦ u (σ i)) = v)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun σ _ hσ ↦ hv (hσ ▸ acc_comp_perm K u σ)
    simp [hemp]

/-- Pointwise evaluation of `arr φ` as the uniform weight $1 / (\varphi)$ on `acc K ⁻¹' {φ}`. -/
@[simp, grind =]
theorem arr_apply {K : ℕ} {X : Type*} [DecidableEq X]
    (φ : KantorovichSym K X) (v : PiLp 1 (fun _ : Fin K ↦ X)) :
    (arr φ).toFun v = if acc K v = φ then 1 / (φ.coefm : ℝ) else 0 := by
  rw [arr_apply_factorial]
  split_ifs with hv
  · have hprod : ((∏ x ∈ φ.supp, (φ.count x).factorial : ℕ) : ℝ) * (φ.coefm : ℝ) =
        (K.factorial : ℝ) := by exact_mod_cast φ.prod_factorial_mul_coefm
    have hK : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero K)
    have hc : (φ.coefm : ℝ) ≠ 0 := Nat.cast_ne_zero.2 φ.coefm_pos.ne'
    rw [div_eq_div_iff hK hc, ← hprod, one_mul]
  · rfl

theorem arr_apply_of_acc_eq {K : ℕ} {X : Type*} {φ : KantorovichSym K X}
    {v : PiLp 1 (fun _ : Fin K ↦ X)} (hv : acc K v = φ) :
    (arr φ).toFun v = 1 / (φ.coefm : ℝ) := by
  classical
  rw [arr_apply, ite_eq_left_iff.2 fun h ↦ absurd hv h]

theorem arr_apply_factorial_of_acc_eq {K : ℕ} {X : Type*} {φ : KantorovichSym K X}
    {v : PiLp 1 (fun _ : Fin K ↦ X)} (hv : acc K v = φ) :
    (arr φ).toFun v = ((∏ x ∈ φ.supp, (φ.count x).factorial : ℕ) : ℝ) / (K.factorial : ℝ) := by
  classical
  rw [arr_apply_factorial, ite_eq_left_iff.2 fun h ↦ absurd hv h]

theorem arr_apply_of_acc_ne {K : ℕ} {X : Type*} {φ : KantorovichSym K X}
    {v : PiLp 1 (fun _ : Fin K ↦ X)} (hv : acc K v ≠ φ) : (arr φ).toFun v = 0 := by
  classical
  rw [arr_apply, ite_eq_right_iff.2 fun h ↦ absurd h hv]

/-- Support characterization: $v \in \mathrm{supp}(\mathrm{arr}(\varphi))$ iff $\mathrm{acc}(v) =
\varphi$. -/
theorem supp_arr {K : ℕ} {X : Type*} (φ : KantorovichSym K X)
    (v : PiLp 1 (fun _ : Fin K ↦ X)) : v ∈ (arr φ).support ↔ acc K v = φ := by
  classical
  rw [FiniteProbMeasure.mem_support_iff, arr_apply]
  have hc : (1 : ℝ) / (φ.coefm : ℝ) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.2 φ.coefm_pos.ne')
  split_ifs with hv
  · exact iff_of_true hc hv
  · simp [hv]

/-- Set coercion of `(arr φ).support` equals the accumulation fiber `acc K ⁻¹' {φ}`. -/
@[simp]
theorem coe_supp_arr {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    ((arr φ).support : Set (PiLp 1 (fun _ : Fin K ↦ X))) = acc K ⁻¹' {φ} := by
  ext v; rw [Finset.mem_coe, supp_arr, Set.mem_preimage, Set.mem_singleton_iff]

/-- The fiber `acc K ⁻¹' {φ}` of ordered $K$-tuples accumulating to $\varphi$ is finite. -/
theorem finite_acc_preimage {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    (acc K ⁻¹' {φ}).Finite := by
  rw [← coe_supp_arr]; exact (arr φ).support.finite_toSet

/-- The fiber `acc K ⁻¹' {φ}` is nonempty for every $\varphi : \mathrm{KantorovichSym}\,K\,X$. -/
theorem nonempty_acc_preimage {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    (acc K ⁻¹' {φ}).Nonempty :=
  let ⟨u, hu⟩ := acc_surjective K X φ; ⟨u, hu⟩

/-- The finite fiber `(arr φ).support` of $K$-tuples accumulating to $\varphi$ has cardinality
`φ.coefm`. -/
@[simp]
theorem card_supp_arr {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    (arr φ).support.card = φ.coefm := by
  have hsum := (arr φ).sum_support_eq_one
  have hcongr : ∑ v ∈ (arr φ).support, (arr φ).toFun v =
      ∑ _v ∈ (arr φ).support, (1 : ℝ) / (φ.coefm : ℝ) :=
    Finset.sum_congr rfl fun v hv ↦ arr_apply_of_acc_eq ((supp_arr φ v).1 hv)
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div,
    div_eq_one_iff_eq (Nat.cast_ne_zero.2 φ.coefm_pos.ne')] at hsum
  exact Nat.cast_inj.1 hsum

/-- Nonemptiness of the finite fiber `(arr φ).support`. -/
theorem supp_arr_nonempty {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    (arr φ).support.Nonempty :=
  Finset.card_pos.1 (by rw [card_supp_arr]; exact φ.coefm_pos)

/-- Over a finite decidable type $X$, exactly `φ.coefm` ordered $K$-tuples accumulate to
$\varphi$. -/
theorem card_filter_acc_eq {K : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (φ : KantorovichSym K X) :
    (Finset.univ.filter (fun v : Fin K → X ↦ acc K (WithLp.toLp 1 v) = φ)).card = φ.coefm := by
  rw [← card_supp_arr φ]
  refine Finset.card_bij (fun v _ ↦ WithLp.toLp 1 v) ?_ ?_ ?_
  · intro v hv; exact (supp_arr φ _).2 (Finset.mem_filter.1 hv).2
  · intro v₁ _ v₂ _ h; exact congrArg WithLp.ofLp h
  · intro u hu; exact ⟨WithLp.ofLp u, Finset.mem_filter.2 ⟨Finset.mem_univ _, (supp_arr φ u).1 hu⟩,
      rfl⟩

/-- Expectation under `arr φ` averages uniformly over the `(arr φ).support` fiber of size
`φ.coefm`. -/
theorem expect_arr {K : ℕ} {X : Type*} (φ : KantorovichSym K X)
    (f : PiLp 1 (fun _ : Fin K ↦ X) → ℝ) :
    (arr φ).integral f = (∑ v ∈ (arr φ).support, f v) / (φ.coefm : ℝ) := by
  rw [FiniteProbMeasure.integral_eq_sum_support, Finset.sum_div]
  exact Finset.sum_congr rfl fun v hv ↦ by
    rw [arr_apply_of_acc_eq ((supp_arr φ v).1 hv), one_div_mul_eq_div]

/-- Pushing `arr φ` forward along `acc K` recovers `FiniteProbMeasure.dirac φ`. -/
@[simp]
theorem map_acc_arr {K : ℕ} {X : Type*} (φ : KantorovichSym K X) :
    (arr φ).map (acc K) = FiniteProbMeasure.dirac φ := by
  classical
  ext ψ
  rw [FiniteProbMeasure.map_apply, FiniteProbMeasure.dirac_apply]
  by_cases hφψ : φ = ψ
  · subst hφψ
    have hfilt : ((arr φ).support.filter fun u ↦ acc K u = φ) = (arr φ).support :=
      Finset.filter_true_of_mem fun u hu ↦ (supp_arr φ u).1 hu
    rw [hfilt, (arr φ).sum_support_eq_one]; simp
  · have hfilt : ((arr φ).support.filter fun u ↦ acc K u = ψ) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun u hu hψ ↦ hφψ (((supp_arr φ u).1 hu).symm.trans hψ)
    rw [hfilt, Finset.sum_empty, ite_eq_right_iff.2 fun h ↦ absurd h hφψ]

/-- Kleisli composition of `arr` followed by deterministic `acc K` equals
`FiniteProbMeasure.dirac`. -/
theorem kleisliComp_arr_acc (K : ℕ) (X : Type*) :
    FiniteProbMeasure.kleisliComp (arr (K := K) (X := X))
      (FiniteProbMeasure.detChannel (acc K)) = FiniteProbMeasure.dirac := by
  ext1 φ
  rw [FiniteProbMeasure.kleisliComp_def]; dsimp only
  rw [FiniteProbMeasure.bind_eq_flatten_map, FiniteProbMeasure.detChannel_def,
    show (fun x ↦ FiniteProbMeasure.dirac (acc K x)) = FiniteProbMeasure.dirac ∘ acc K from rfl,
    ← FiniteProbMeasure.map_comp, FiniteProbMeasure.flatten_map_dirac, map_acc_arr]

private lemma flrn_mem_supp_of_ne_zero {K : ℕ} {X : Type*} (φ : KantorovichSym K X)
    (x : X) (hx : (φ.count x : ℝ) / (K : ℝ) ≠ 0) : x ∈ φ.supp := by
  rw [KantorovichSym.mem_supp_iff, Nat.pos_iff_ne_zero]
  intro h0; simp [h0] at hx

/-- Frequentist learning normalizing a nonempty multiset $\varphi : \mathrm{KantorovichSym}\,K\,X$
($K > 0$) to a probability distribution with weights $\varphi(x) / K$. -/
noncomputable def flrn {K : ℕ} [NeZero K] {X : Type*} (φ : KantorovichSym K X) :
    FiniteProbMeasure X where
  toFun := Finsupp.onFinset φ.supp (fun x ↦ (φ.count x : ℝ) / (K : ℝ))
    (flrn_mem_supp_of_ne_zero φ)
  nonneg _ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  sum_eq_one := by
    rw [Finsupp.onFinset_sum _ (fun _ ↦ rfl), ← Finset.sum_div, ← Nat.cast_sum,
      φ.sum_count_supp, div_self (Nat.cast_ne_zero.2 (NeZero.ne K))]

@[simp, grind =] theorem flrn_apply {K : ℕ} [NeZero K] {X : Type*} (φ : KantorovichSym K X)
    (x : X) : (flrn φ).toFun x = (φ.count x : ℝ) / (K : ℝ) := by
  exact Finsupp.onFinset_apply (hf := flrn_mem_supp_of_ne_zero φ)

@[simp] theorem supp_flrn {K : ℕ} [NeZero K] {X : Type*} (φ : KantorovichSym K X) :
    (flrn φ).support = φ.supp := by
  ext x
  rw [FiniteProbMeasure.mem_support_iff, flrn_apply, KantorovichSym.mem_supp_iff,
    div_ne_zero_iff, Nat.cast_ne_zero, Nat.pos_iff_ne_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Nat.cast_ne_zero.2 (NeZero.ne K)⟩⟩

/-- Frequentist learning `flrn` is injective at fixed positive size $K$. -/
theorem flrn_injective (K : ℕ) [NeZero K] (X : Type*) :
    Function.Injective (flrn (K := K) (X := X)) := fun φ ψ h ↦
  KantorovichSym.ext_count fun x ↦ by
    have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
    have hx := congrArg (fun μ : FiniteProbMeasure X ↦ μ.toFun x) h
    rw [flrn_apply, flrn_apply, div_left_inj₀ hK] at hx
    exact Nat.cast_inj.1 hx

/-- Naturality of frequentist learning `flrn` with respect to maps $f : X \to Y$. -/
@[simp]
theorem flrn_map {K : ℕ} [NeZero K] {X Y : Type*} (f : X → Y) (φ : KantorovichSym K X) :
    flrn (φ.map f) = (flrn φ).map f := by
  classical
  ext y
  rw [flrn_apply, FiniteProbMeasure.map_apply, supp_flrn, KantorovichSym.count_map, Nat.cast_sum,
    Finset.sum_div]
  simp_rw [flrn_apply]

@[simp] theorem flrn_replicate (K : ℕ) [NeZero K] {X : Type*} (x : X) :
    flrn (KantorovichSym.replicate K x) = FiniteProbMeasure.dirac x := by
  classical
  ext y
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  rw [flrn_apply, KantorovichSym.count_replicate, FiniteProbMeasure.dirac_apply]
  by_cases hyx : y = x
  · subst hyx; simp [hK]
  · simp [hyx, Ne.symm hyx]

@[simp] theorem flrn_nsmulSym {n K : ℕ} [NeZero n] [NeZero K] {X : Type*}
    (φ : KantorovichSym K X) : flrn (nsmulSym n φ) = flrn φ := by
  ext x
  rw [flrn_apply, count_nsmulSym, flrn_apply, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (NeZero.ne n))]

/-- Frequentist learning on a multiset sum `φ.add ψ` ($K, L > 0$) is the weighted convex
combination $(K / (K + L)) \cdot \mathrm{flrn}(\varphi) + (L / (K + L)) \cdot
\mathrm{flrn}(\psi)$. -/
theorem flrn_add {K L : ℕ} [NeZero K] [NeZero L] {X : Type*}
    (φ : KantorovichSym K X) (ψ : KantorovichSym L X) :
    flrn (φ.add ψ) =
      (flrn φ).convexComb (flrn ψ) (t := (L : ℝ) / ((K + L : ℕ) : ℝ))
        (div_nonneg (Nat.cast_nonneg L) (Nat.cast_nonneg (K + L)))
        (div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_left L K) (Nat.cast_nonneg (K + L))) := by
  ext x
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hKL : ((K + L : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := NeZero.ne K; omega)
  rw [flrn_apply, KantorovichSym.count_add, FiniteProbMeasure.convexComb_apply,
    flrn_apply, flrn_apply]
  push_cast at *; field_simp; ring

/-- Frequentist learning commutes with tensor products of multisets and distributions. -/
theorem flrn_prod {K L : ℕ} [NeZero K] [NeZero L] {X Y : Type*}
    (φ : KantorovichSym K X) (ψ : KantorovichSym L Y) :
    flrn (φ.prod ψ) = (flrn φ).prod (flrn ψ) := by
  ext p
  rw [flrn_apply, KantorovichSym.count_prod, FiniteProbMeasure.prod_apply, flrn_apply, flrn_apply]
  push_cast
  exact (div_mul_div_comm (φ.count p.1 : ℝ) (K : ℝ) (ψ.count p.2 : ℝ) (L : ℝ)).symm

/-- Empirical expectation of $f : X \to \mathbb{R}$ under `flrn (acc K u)` equals the sample mean
$\frac{1}{K} \sum_{i < K} f(u_i)$. -/
theorem expect_flrn_acc {K : ℕ} [NeZero K] {X : Type*}
    (u : PiLp 1 (fun _ : Fin K ↦ X)) (f : X → ℝ) :
    (flrn (acc K u)).integral f = (∑ i : Fin K, f (u i)) / (K : ℝ) := by
  classical
  rw [FiniteProbMeasure.integral_eq_sum_support, supp_flrn, supp_acc]
  have hcongr : ∑ x ∈ Finset.univ.image (fun i : Fin K ↦ u i),
      (flrn (acc K u)).toFun x * f x =
      ∑ x ∈ Finset.univ.image (fun i : Fin K ↦ u i),
        (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ u i = x), f (u i)) / (K : ℝ) :=
    Finset.sum_congr rfl fun x _ ↦ by
      rw [flrn_apply, count_acc]
      have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ u i = x), f (u i) =
          ((Finset.univ.filter (fun i : Fin K ↦ u i = x)).card : ℝ) * f x := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
      rw [hconst, mul_div_right_comm]
  rw [hcongr, ← Finset.sum_div]
  congr 1
  exact Finset.sum_fiberwise_of_maps_to (g := fun i : Fin K ↦ u i)
    (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) (fun i ↦ f (u i))

/-- Coordinatewise zipping of two $K$-tuples into `PiLp 1 (fun _ : Fin K ↦ X × Y)`. -/
def zipProd {K : ℕ} {X Y : Type*}
    (u : PiLp 1 (fun _ : Fin K ↦ X)) (v : PiLp 1 (fun _ : Fin K ↦ Y)) :
    PiLp 1 (fun _ : Fin K ↦ X × Y) := WithLp.toLp 1 (fun i ↦ (u i, v i))

lemma zipProd_def {K : ℕ} {X Y : Type*}
    (u : PiLp 1 (fun _ : Fin K ↦ X)) (v : PiLp 1 (fun _ : Fin K ↦ Y)) :
    zipProd u v = WithLp.toLp 1 (fun i ↦ (u i, v i)) := by rfl
@[simp, grind =] lemma zipProd_apply {K : ℕ} {X Y : Type*}
    (u : PiLp 1 (fun _ : Fin K ↦ X)) (v : PiLp 1 (fun _ : Fin K ↦ Y)) (i : Fin K) :
    zipProd u v i = (u i, v i) := by rfl

/-- Multiset decoupling map $\mathrm{dcplPair}(\tau) = (\mathcal{M}(\pi_1)(\tau),
\mathcal{M}(\pi_2)(\tau))$ on plain product types $X \times Y$. -/
def dcplPair {K : ℕ} {X Y : Type*} (τ : KantorovichSym K (X × Y)) :
    KantorovichSym K X × KantorovichSym K Y := (τ.map Prod.fst, τ.map Prod.snd)

lemma dcplPair_def {K : ℕ} {X Y : Type*} (τ : KantorovichSym K (X × Y)) :
    dcplPair τ = (τ.map Prod.fst, τ.map Prod.snd) := by rfl
@[simp, grind =] lemma dcplPair_fst {K : ℕ} {X Y : Type*} (τ : KantorovichSym K (X × Y)) :
    (dcplPair τ).1 = τ.map Prod.fst := by rfl
@[simp, grind =] lemma dcplPair_snd {K : ℕ} {X Y : Type*} (τ : KantorovichSym K (X × Y)) :
    (dcplPair τ).2 = τ.map Prod.snd := by rfl

/-- Multiset decoupling map into `WithLp 1 (KantorovichSym K X × KantorovichSym K Y)`. -/
def dcpl {K : ℕ} {X Y : Type*} (τ : KantorovichSym K (WithLp 1 (X × Y))) :
    WithLp 1 (KantorovichSym K X × KantorovichSym K Y) :=
  WithLp.toLp 1 (τ.map WithLp.fst, τ.map WithLp.snd)

lemma dcpl_def {K : ℕ} {X Y : Type*} (τ : KantorovichSym K (WithLp 1 (X × Y))) :
    dcpl τ = WithLp.toLp 1 (τ.map WithLp.fst, τ.map WithLp.snd) := by rfl
@[simp, grind =] lemma dcpl_fst {K : ℕ} {X Y : Type*}
    (τ : KantorovichSym K (WithLp 1 (X × Y))) : (dcpl τ).fst = τ.map WithLp.fst := by rfl
@[simp, grind =] lemma dcpl_snd {K : ℕ} {X Y : Type*}
    (τ : KantorovichSym K (WithLp 1 (X × Y))) : (dcpl τ).snd = τ.map WithLp.snd := by rfl

/-- Commuting decoupling-accumulation-zip triangle: `dcplPair (acc K (zipProd u v)) =
(acc K u, acc K v)`. -/
@[simp]
theorem decouple_acc_zip {K : ℕ} {X Y : Type*}
    (u : PiLp 1 (fun _ : Fin K ↦ X)) (v : PiLp 1 (fun _ : Fin K ↦ Y)) :
    dcplPair (acc K (zipProd u v)) = (acc K u, acc K v) := by
  ext1 <;> simp [dcplPair_def, KantorovichSym.map_acc]

/-- Commuting decoupling-accumulation-zip triangle for `dcpl` and `OptimalTransport.zipPiLpEquiv`
on $\ell^1$-products. -/
@[simp]
theorem dcpl_acc_zipPiLpEquiv {K : ℕ} {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (p : WithLp 1 (PiLp 1 (fun _ : Fin K ↦ X) × PiLp 1 (fun _ : Fin K ↦ Y))) :
    dcpl (acc K (zipPiLpEquiv X Y K p)) = WithLp.toLp 1 (acc K p.fst, acc K p.snd) := by
  rw [WithLp.ext_iff]; ext1 <;> simp [dcpl_def, KantorovichSym.map_acc]

/-- Surjectivity of the multiset decoupling map `dcplPair`. -/
theorem decouple_surjective (K : ℕ) (X Y : Type*) :
    Function.Surjective (dcplPair (K := K) (X := X) (Y := Y)) := by
  rintro ⟨φ, ψ⟩
  obtain ⟨u, rfl⟩ := acc_surjective K X φ
  obtain ⟨v, rfl⟩ := acc_surjective K Y ψ
  exact ⟨acc K (zipProd u v), decouple_acc_zip u v⟩

/-- Surjectivity of the $\ell^1$-product multiset decoupling map `dcpl`. -/
theorem dcpl_surjective (K : ℕ) (X Y : Type*) :
    Function.Surjective (dcpl (K := K) (X := X) (Y := Y)) := fun p ↦ by
  obtain ⟨u, hu⟩ := acc_surjective K X p.fst
  obtain ⟨v, hv⟩ := acc_surjective K Y p.snd
  refine ⟨acc K (WithLp.toLp 1 (fun i ↦ WithLp.toLp 1 (u i, v i))), ?_⟩
  rw [WithLp.ext_iff]
  exact Prod.ext (by simpa [dcpl_def, KantorovichSym.map_acc] using hu)
    (by simpa [dcpl_def, KantorovichSym.map_acc] using hv)

/-- Characterization of the multiset coupling fiber `dcplPair ⁻¹' {(φ, ψ)}` as the accumulations
of zipped representatives of $\varphi$ and $\psi$. -/
theorem decouple_preimage_eq {K : ℕ} {X Y : Type*}
    (φ : KantorovichSym K X) (ψ : KantorovichSym K Y) :
    dcplPair ⁻¹' {(φ, ψ)} =
      { τ | ∃ (u : PiLp 1 (fun _ : Fin K ↦ X)) (v : PiLp 1 (fun _ : Fin K ↦ Y)),
        acc K u = φ ∧ acc K v = ψ ∧ acc K (zipProd u v) = τ } := by
  ext τ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · intro hτ
    obtain ⟨z, rfl⟩ := acc_surjective K (X × Y) τ
    let u : PiLp 1 (fun _ : Fin K ↦ X) := WithLp.toLp 1 (fun i ↦ (z i).1)
    let v : PiLp 1 (fun _ : Fin K ↦ Y) := WithLp.toLp 1 (fun i ↦ (z i).2)
    have hz : zipProd u v = z := by ext i <;> simp [u, v]
    have h1 : acc K u = φ := by simpa [dcplPair_def, u] using congrArg Prod.fst hτ
    have h2 : acc K v = ψ := by simpa [dcplPair_def, v] using congrArg Prod.snd hτ
    exact ⟨u, v, h1, h2, by rw [hz]⟩
  · rintro ⟨u, v, rfl, rfl, rfl⟩; exact decouple_acc_zip u v

/-- Finiteness of the set `dcplPair ⁻¹' {(φ, ψ)}` of multiset couplings of $\varphi$ and $\psi$. -/
theorem finite_decouple_preimage {K : ℕ} {X Y : Type*}
    (φ : KantorovichSym K X) (ψ : KantorovichSym K Y) :
    (dcplPair ⁻¹' {(φ, ψ)}).Finite := by
  rw [decouple_preimage_eq]
  refine (((arr φ).support ×ˢ (arr ψ).support : Finset _).finite_toSet.image
    (fun p ↦ acc K (zipProd p.1 p.2))).subset ?_
  rintro _ ⟨u, v, hu, hv, rfl⟩
  exact ⟨(u, v), Finset.mem_coe.2 (Finset.mem_product.2
    ⟨(supp_arr φ u).2 hu, (supp_arr ψ v).2 hv⟩), rfl⟩

private lemma withLp_one_dist {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (p q : WithLp 1 (A × B)) : dist p q = dist p.fst q.fst + dist p.snd q.snd := by
  rw [WithLp.prod_dist_eq_add (by simp)]; simp

private lemma piLp_one_dist {n : ℕ} {A : Type*} [PseudoMetricSpace A]
    (x y : PiLp 1 (fun _ : Fin n ↦ A)) : dist x y = ∑ i : Fin n, dist (x i) (y i) := by
  rw [PiLp.dist_eq_sum (by simp)]; simp

/-- Empirical expected distance under `flrn (acc K (zipProd u v))` equals $\frac{1}{K} d_{X^K}(u,
v)$. -/
theorem expect_flrn_acc_zip {K : ℕ} [NeZero K] {X : Type*} [PseudoMetricSpace X]
    (u v : PiLp 1 (fun _ : Fin K ↦ X)) :
    (flrn (acc K (zipProd u v))).integral (fun p ↦ dist p.1 p.2) = dist u v / (K : ℝ) := by
  rw [expect_flrn_acc, piLp_one_dist]; rfl

/-! ### Multiset Kantorovich metric and functoriality -/

/-- Normalized Kantorovich distance on `KantorovichSym K X`: $0$ for $K = 0$, and
$\inf \{ \frac{1}{K} d_{X^K}(u, v) \mid \mathrm{acc}(u) = \varphi,\, \mathrm{acc}(v) = \psi \}$
for $K > 0$. -/
noncomputable def symKantorovichDist {K : ℕ} {X : Type*} [PseudoMetricSpace X]
    (φ ψ : KantorovichSym K X) : ℝ :=
  if K = 0 then 0
  else sInf { r : ℝ | ∃ (u v : PiLp 1 (fun _ : Fin K ↦ X)),
    acc K u = φ ∧ acc K v = ψ ∧ dist u v / (K : ℝ) = r }

private lemma aligned_dist_set_eq_image {K : ℕ} {X : Type*} [PseudoMetricSpace X]
    {φ ψ : KantorovichSym K X} {u₀ v₀ : PiLp 1 (fun _ : Fin K ↦ X)}
    (hu₀ : acc K u₀ = φ) (hv₀ : acc K v₀ = ψ) :
    { r : ℝ | ∃ (u v : PiLp 1 (fun _ : Fin K ↦ X)),
        acc K u = φ ∧ acc K v = ψ ∧ dist u v / (K : ℝ) = r } =
      (fun σ : Equiv.Perm (Fin K) ↦
        dist u₀ (WithLp.toLp 1 (fun i ↦ v₀ (σ i))) / (K : ℝ)) '' Set.univ := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    obtain ⟨σ₁, rfl⟩ := acc_eq_acc_iff.1 (hu₀.trans hu.symm)
    obtain ⟨σ₂, rfl⟩ := acc_eq_acc_iff.1 (hv₀.trans hv.symm)
    refine ⟨σ₂ * σ₁⁻¹, ?_⟩
    congr 1
    rw [piLp_one_dist, piLp_one_dist,
      ← Equiv.sum_comp σ₁ (fun j ↦ dist (u₀ j) (v₀ ((σ₂ * σ₁⁻¹) j)))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  · rintro ⟨σ, rfl⟩
    exact ⟨u₀, WithLp.toLp 1 (fun i ↦ v₀ (σ i)), hu₀, (acc_comp_perm K v₀ σ).trans hv₀, rfl⟩

private lemma exists_aligned_right_of_acc_eq {K : ℕ} (hK : K ≠ 0) {X : Type*}
    [PseudoMetricSpace X] {φ ψ : KantorovichSym K X}
    {u₀ : PiLp 1 (fun _ : Fin K ↦ X)} (hu₀ : acc K u₀ = φ) :
    ∃ v : PiLp 1 (fun _ : Fin K ↦ X),
      acc K v = ψ ∧ dist u₀ v / (K : ℝ) = symKantorovichDist φ ψ := by
  classical
  obtain ⟨v₀, hv₀⟩ := acc_surjective K X ψ
  let g : Equiv.Perm (Fin K) → ℝ :=
    fun σ ↦ dist u₀ (WithLp.toLp 1 (fun i ↦ v₀ (σ i))) / (K : ℝ)
  have hset := aligned_dist_set_eq_image hu₀ hv₀
  have hcoe : g '' Set.univ = g '' ↑(Finset.univ : Finset (Equiv.Perm (Fin K))) := by simp
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  refine ⟨WithLp.toLp 1 (fun i ↦ v₀ (σ i)), (acc_comp_perm K v₀ σ).trans hv₀, ?_⟩
  rw [symKantorovichDist, ite_eq_right_iff.2 fun h ↦ absurd h hK, hset, hcoe,
    ← Finset.inf'_eq_csInf_image Finset.univ Finset.univ_nonempty g]
  exact hσ.symm

private lemma symKantorovichDist_le_of_acc_eq_aux {K : ℕ} (hK : K ≠ 0) {X : Type*}
    [PseudoMetricSpace X] {φ ψ : KantorovichSym K X}
    {u v : PiLp 1 (fun _ : Fin K ↦ X)} (hu : acc K u = φ) (hv : acc K v = ψ) :
    symKantorovichDist φ ψ ≤ dist u v / (K : ℝ) := by
  rw [symKantorovichDist, ite_eq_right_iff.2 fun h ↦ absurd h hK]
  exact csInf_le ⟨0, by rintro r ⟨_, _, _, _, rfl⟩; positivity⟩ ⟨u, v, hu, hv, rfl⟩

private lemma symKantorovichDist_self {K : ℕ} {X : Type*} [PseudoMetricSpace X]
    (φ : KantorovichSym K X) : symKantorovichDist φ φ = 0 := by
  by_cases hK : K = 0
  · simp [symKantorovichDist, hK]
  · obtain ⟨u, hu⟩ := acc_surjective K X φ
    obtain ⟨v, _, hv⟩ := exists_aligned_right_of_acc_eq hK hu
    have hle := symKantorovichDist_le_of_acc_eq_aux hK hu hu
    rw [dist_self, zero_div] at hle
    exact le_antisymm hle (by rw [← hv]; positivity)

private lemma symKantorovichDist_comm {K : ℕ} {X : Type*} [PseudoMetricSpace X]
    (φ ψ : KantorovichSym K X) : symKantorovichDist φ ψ = symKantorovichDist ψ φ := by
  by_cases hK : K = 0
  · simp [symKantorovichDist, hK]
  · have hsymm : ∀ a b : KantorovichSym K X,
        symKantorovichDist a b ≤ symKantorovichDist b a := fun a b ↦ by
      obtain ⟨v, hv⟩ := acc_surjective K X b
      obtain ⟨u, hu, huv⟩ := exists_aligned_right_of_acc_eq hK hv
      calc symKantorovichDist a b ≤ dist u v / (K : ℝ) :=
            symKantorovichDist_le_of_acc_eq_aux hK hu hv
        _ = dist v u / (K : ℝ) := by rw [dist_comm]
        _ = symKantorovichDist b a := huv
    exact le_antisymm (hsymm φ ψ) (hsymm ψ φ)

private lemma symKantorovichDist_triangle {K : ℕ} {X : Type*} [PseudoMetricSpace X]
    (φ ψ χ : KantorovichSym K X) :
    symKantorovichDist φ χ ≤ symKantorovichDist φ ψ + symKantorovichDist ψ χ := by
  by_cases hK : K = 0
  · simp [symKantorovichDist, hK]
  · obtain ⟨v, hv⟩ := acc_surjective K X ψ
    obtain ⟨u, hu, hvu⟩ := exists_aligned_right_of_acc_eq hK (ψ := φ) hv
    obtain ⟨w, hw, hvw⟩ := exists_aligned_right_of_acc_eq hK (ψ := χ) hv
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK)
    calc symKantorovichDist φ χ ≤ dist u w / (K : ℝ) :=
          symKantorovichDist_le_of_acc_eq_aux hK hu hw
      _ ≤ (dist u v + dist v w) / (K : ℝ) :=
          div_le_div_of_nonneg_right (dist_triangle u v w) hKpos.le
      _ = dist v u / (K : ℝ) + dist v w / (K : ℝ) := by rw [add_div, dist_comm u v]
      _ = symKantorovichDist φ ψ + symKantorovichDist ψ χ := by
          rw [hvu, hvw, symKantorovichDist_comm ψ φ]

/-- Pseudometric space structure on `KantorovichSym K X` given by `symKantorovichDist`. -/
noncomputable instance instPseudoMetricSpaceKantorovichSym {K : ℕ} {X : Type*}
    [PseudoMetricSpace X] : PseudoMetricSpace (KantorovichSym K X) where
  dist := symKantorovichDist
  dist_self := by exact symKantorovichDist_self
  dist_comm := by exact symKantorovichDist_comm
  dist_triangle := by exact symKantorovichDist_triangle

/-- Definitional bridge `dist φ ψ = symKantorovichDist φ ψ` on `KantorovichSym K X`. -/
theorem dist_eq_symKantorovichDist {K : ℕ} {X : Type*} [PseudoMetricSpace X]
    (φ ψ : KantorovichSym K X) : dist φ ψ = symKantorovichDist φ ψ := by rfl

/-- Metric space structure on `KantorovichSym K X` when $X$ is a metric space. -/
noncomputable instance instMetricSpaceKantorovichSym {K : ℕ} {X : Type*} [MetricSpace X] :
    MetricSpace (KantorovichSym K X) where
  eq_of_dist_eq_zero {φ ψ} h := by
    by_cases hK : K = 0
    · subst hK; exact Subsingleton.elim φ ψ
    · obtain ⟨u, hu⟩ := acc_surjective K X φ
      obtain ⟨v, hv, huv⟩ := exists_aligned_right_of_acc_eq hK (ψ := ψ) hu
      rw [← dist_eq_symKantorovichDist, h, div_eq_zero_iff] at huv
      have hd0 : dist u v = 0 := huv.resolve_right (Nat.cast_ne_zero.2 hK)
      rw [piLp_one_dist] at hd0
      have huv_eq : u = v := by
        ext i
        exact eq_of_dist_eq_zero
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ dist_nonneg).1 hd0 i (Finset.mem_univ i))
      rw [← hu, ← hv, huv_eq]

/-- For $K = 0$, the Kantorovich distance between multisets in `KantorovichSym 0 X` is $0$. -/
@[simp]
theorem dist_kantorovichSym_zero {X : Type*} [PseudoMetricSpace X]
    (φ ψ : KantorovichSym 0 X) : dist φ ψ = 0 :=
  Subsingleton.elim φ ψ ▸ dist_self φ

/-- Sequence-alignment infimum formula for `dist φ ψ` when $K > 0$. -/
theorem dist_eq_sInf_aligned_seqs {K : ℕ} [NeZero K] {X : Type*} [PseudoMetricSpace X]
    (φ ψ : KantorovichSym K X) :
    dist φ ψ = sInf { r : ℝ | ∃ (u v : PiLp 1 (fun _ : Fin K ↦ X)),
      acc K u = φ ∧ acc K v = ψ ∧ dist u v / (K : ℝ) = r } := by
  rw [dist_eq_symKantorovichDist, symKantorovichDist,
    ite_eq_right_iff.2 fun h ↦ absurd h (NeZero.ne K)]

/-- Equality of the multiset-coupling infimum and the sequence-alignment infimum for $K > 0$. -/
theorem mltMetricEqn {K : ℕ} [NeZero K] {X : Type*} [PseudoMetricSpace X]
    (φ ψ : KantorovichSym K X) :
    sInf { r : ℝ | ∃ τ : KantorovichSym K (X × X),
        dcplPair τ = (φ, ψ) ∧ (flrn τ).integral (fun p ↦ dist p.1 p.2) = r } =
      sInf { r : ℝ | ∃ (u v : PiLp 1 (fun _ : Fin K ↦ X)),
        acc K u = φ ∧ acc K v = ψ ∧ dist u v / (K : ℝ) = r } := by
  congr 1; ext r; constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨u, v, hu, hv, rfl⟩ := (decouple_preimage_eq φ ψ).subset hτ
    exact ⟨u, v, hu, hv, (expect_flrn_acc_zip u v).symm⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    exact ⟨acc K (zipProd u v), by rw [decouple_acc_zip, hu, hv], expect_flrn_acc_zip u v⟩

/-- Multiset-coupling infimum formula for `dist φ ψ` when $K > 0$. -/
theorem dist_eq_sInf_multiset_couplings {K : ℕ} [NeZero K] {X : Type*} [PseudoMetricSpace X]
    (φ ψ : KantorovichSym K X) :
    dist φ ψ = sInf { r : ℝ | ∃ τ : KantorovichSym K (X × X),
      dcplPair τ = (φ, ψ) ∧ (flrn τ).integral (fun p ↦ dist p.1 p.2) = r } := by
  rw [mltMetricEqn, dist_eq_sInf_aligned_seqs]

/-- Upper bound on `dist φ ψ` from any aligned pair of sequences accumulating to $\varphi$ and
$\psi$. -/
theorem dist_le_of_acc_eq {K : ℕ} [NeZero K] {X : Type*} [PseudoMetricSpace X]
    {φ ψ : KantorovichSym K X} {u v : PiLp 1 (fun _ : Fin K ↦ X)}
    (hu : acc K u = φ) (hv : acc K v = ψ) : dist φ ψ ≤ dist u v / (K : ℝ) :=
  symKantorovichDist_le_of_acc_eq_aux (NeZero.ne K) hu hv

/-- Upper bound on `dist φ ψ` from any multiset coupling $\tau \in \mathrm{dcplPair}^{-1}(\varphi,
\psi)$. -/
theorem dist_le_of_dcplPair_eq {K : ℕ} [NeZero K] {X : Type*} [PseudoMetricSpace X]
    {φ ψ : KantorovichSym K X} {τ : KantorovichSym K (X × X)} (hτ : dcplPair τ = (φ, ψ)) :
    dist φ ψ ≤ (flrn τ).integral (fun p ↦ dist p.1 p.2) := by
  obtain ⟨u, v, hu, hv, rfl⟩ := (decouple_preimage_eq φ ψ).subset hτ
  rw [expect_flrn_acc_zip]; exact dist_le_of_acc_eq hu hv

/-- Attainment of the sequence-alignment infimum: there exist $u, v \in X^K$ with $\mathrm{acc}(u) =
\varphi$, $\mathrm{acc}(v) = \psi$, and $\frac{1}{K} d_{X^K}(u, v) = d(\varphi, \psi)$. -/
theorem exists_optimal_aligned_seqs {K : ℕ} [NeZero K] {X : Type*} [PseudoMetricSpace X]
    (φ ψ : KantorovichSym K X) :
    ∃ (u v : PiLp 1 (fun _ : Fin K ↦ X)),
      acc K u = φ ∧ acc K v = ψ ∧ dist u v / (K : ℝ) = dist φ ψ := by
  obtain ⟨u, hu⟩ := acc_surjective K X φ
  obtain ⟨v, hv, huv⟩ := exists_aligned_right_of_acc_eq (NeZero.ne K) (ψ := ψ) hu
  exact ⟨u, v, hu, hv, huv⟩

/-- Attainment of the multiset-coupling infimum: there exists a multiset coupling $\tau \in
\mathrm{KantorovichSym}\,K\,(X \times X)$ with $\mathrm{dcplPair}(\tau) = (\varphi, \psi)$ and
$\mathbb{E}_{\mathrm{flrn}(\tau)}[d_X] = d(\varphi, \psi)$. -/
theorem exists_optimal_multiset_coupling {K : ℕ} [NeZero K] {X : Type*} [PseudoMetricSpace X]
    (φ ψ : KantorovichSym K X) :
    ∃ τ : KantorovichSym K (X × X),
      dcplPair τ = (φ, ψ) ∧ (flrn τ).integral (fun p ↦ dist p.1 p.2) = dist φ ψ := by
  obtain ⟨u, v, hu, hv, huv⟩ := exists_optimal_aligned_seqs φ ψ
  exact ⟨acc K (zipProd u v), by rw [decouple_acc_zip, hu, hv],
    (expect_flrn_acc_zip u v).trans huv⟩

/-- Frequentist learning `flrn` is $1$-Lipschitz (short) for $K > 0$. -/
theorem lipschitzWith_flrn (K : ℕ) [NeZero K] (X : Type*) [MetricSpace X] :
    LipschitzWith 1 (flrn (K := K) (X := X)) := by
  refine LipschitzWith.mk_one fun φ ψ ↦ ?_
  obtain ⟨τ, hτ, hopt⟩ := exists_optimal_multiset_coupling φ ψ
  have hcpl : flrn τ ∈ (flrn φ).couplings (flrn ψ) := by
    rw [FiniteProbMeasure.mem_couplings_iff, ← flrn_map, ← flrn_map]
    exact ⟨congrArg flrn (congrArg Prod.fst hτ), congrArg flrn (congrArg Prod.snd hτ)⟩
  rw [← hopt]
  exact FiniteProbMeasure.dist_le_of_mem_couplings hcpl

/-- Scalar multiplication `nsmulSym n` on fixed-size multisets is $1$-Lipschitz (short). -/
theorem lipschitzWith_nsmulSym (n : ℕ) {K : ℕ} {X : Type*} [PseudoMetricSpace X] :
    LipschitzWith 1 (nsmulSym n (K := K) (X := X)) := by
  refine LipschitzWith.mk_one fun φ ψ ↦ ?_
  by_cases hnK : n * K = 0
  · rw [dist_eq_symKantorovichDist, symKantorovichDist,
      ite_eq_left_iff.2 fun h ↦ absurd hnK h]
    exact dist_nonneg
  · have hn : NeZero n := ⟨fun h ↦ hnK (by simp [h])⟩
    have hK : NeZero K := ⟨fun h ↦ hnK (by simp [h])⟩
    have hnK' : NeZero (n * K) := ⟨hnK⟩
    obtain ⟨τ, hτ, hopt⟩ := exists_optimal_multiset_coupling φ ψ
    have hns : dcplPair (nsmulSym n τ) = (nsmulSym n φ, nsmulSym n ψ) := by
      rw [dcplPair_def, map_nsmulSym, map_nsmulSym,
        ← dcplPair_fst, ← dcplPair_snd, hτ]
    calc dist (nsmulSym n φ) (nsmulSym n ψ)
        ≤ (flrn (nsmulSym n τ)).integral (fun p ↦ dist p.1 p.2) := dist_le_of_dcplPair_eq hns
      _ = (flrn τ).integral (fun p ↦ dist p.1 p.2) := by rw [flrn_nsmulSym]
      _ = dist φ ψ := hopt

private lemma exists_aligned_seqs_mul (K : ℕ) {X : Type*} [PseudoMetricSpace X]
    (φ ψ : KantorovichSym K X) :
    ∃ (u v : PiLp 1 (fun _ : Fin K ↦ X)),
      acc K u = φ ∧ acc K v = ψ ∧ dist u v = (K : ℝ) * dist φ ψ := by
  by_cases hK : K = 0
  · subst hK
    exact ⟨WithLp.toLp 1 Fin.elim0, WithLp.toLp 1 Fin.elim0,
      Subsingleton.elim _ _, Subsingleton.elim _ _, by simp⟩
  · have : NeZero K := ⟨hK⟩
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK)
    obtain ⟨u, v, hu, hv, huv⟩ := exists_optimal_aligned_seqs φ ψ
    exact ⟨u, v, hu, hv, ((div_eq_iff hKpos.ne').1 huv).trans (mul_comm _ _)⟩

private lemma mul_dist_acc_le (K : ℕ) {X : Type*} [PseudoMetricSpace X]
    (u v : PiLp 1 (fun _ : Fin K ↦ X)) :
    (K : ℝ) * dist (acc K u) (acc K v) ≤ dist u v := by
  by_cases hK : K = 0
  · subst hK; simp [dist_nonneg]
  · have : NeZero K := ⟨hK⟩
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK)
    exact (mul_le_mul_of_nonneg_left (dist_le_of_acc_eq rfl rfl) hKpos.le).trans_eq
      (mul_div_cancel₀ _ hKpos.ne')

/-- Weighted convexity inequality $(K + L) \cdot d(\varphi + \psi, \varphi' + \psi') \le
K \cdot d(\varphi, \varphi') + L \cdot d(\psi, \psi')$ for multiset addition. -/
theorem mul_dist_add_sym_le {K L : ℕ} {X : Type*} [PseudoMetricSpace X]
    (φ φ' : KantorovichSym K X) (ψ ψ' : KantorovichSym L X) :
    ((K + L : ℕ) : ℝ) * dist (φ.add ψ) (φ'.add ψ') ≤
      (K : ℝ) * dist φ φ' + (L : ℝ) * dist ψ ψ' := by
  obtain ⟨u, u', hu, hu', huu'⟩ := exists_aligned_seqs_mul K φ φ'
  obtain ⟨v, v', hv, hv', hvv'⟩ := exists_aligned_seqs_mul L ψ ψ'
  calc ((K + L : ℕ) : ℝ) * dist (φ.add ψ) (φ'.add ψ')
      = ((K + L : ℕ) : ℝ) * dist (acc (K + L) (WithLp.toLp 1 (Fin.append u v)))
          (acc (K + L) (WithLp.toLp 1 (Fin.append u' v'))) := by
        rw [← hu, ← hv, ← hu', ← hv', KantorovichSym.add_acc_append, KantorovichSym.add_acc_append]
    _ ≤ dist (WithLp.toLp 1 (Fin.append u v) : PiLp 1 (fun _ : Fin (K + L) ↦ X))
          (WithLp.toLp 1 (Fin.append u' v')) := mul_dist_acc_le (K + L) _ _
    _ = dist u u' + dist v v' := by
        rw [piLp_one_dist, piLp_one_dist, piLp_one_dist]
        simpa using Fin.sum_univ_add fun k ↦ dist (Fin.append u v k) (Fin.append u' v' k)
    _ = (K : ℝ) * dist φ φ' + (L : ℝ) * dist ψ ψ' := by rw [huu', hvv']

/-- Multiset addition `KantorovichSym.add` is $1$-Lipschitz (short) on the $\ell^1$-product
`WithLp 1 (KantorovichSym K X × KantorovichSym L X)`. -/
theorem lipschitzWith_add_sym (K L : ℕ) (X : Type*) [PseudoMetricSpace X] :
    LipschitzWith 1
      (fun p : WithLp 1 (KantorovichSym K X × KantorovichSym L X) ↦ p.fst.add p.snd) := by
  refine LipschitzWith.mk_one fun p q ↦ ?_
  rw [withLp_one_dist]
  by_cases hKL : K + L = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 hKL; simp
  · have hKLpos : (0 : ℝ) < ((K + L : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hKL)
    have hmul := mul_dist_add_sym_le p.fst q.fst p.snd q.snd
    have h1 : (K : ℝ) * dist p.fst q.fst ≤ ((K + L : ℕ) : ℝ) * dist p.fst q.fst :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right K L) dist_nonneg
    have h2 : (L : ℝ) * dist p.snd q.snd ≤ ((K + L : ℕ) : ℝ) * dist p.snd q.snd :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left L K) dist_nonneg
    exact le_of_mul_le_mul_left (by linarith) hKLpos

/-- Functoriality on Lipschitz maps: if $f : X \to Y$ is $M$-Lipschitz, then
`KantorovichSym.map f` is $M$-Lipschitz on `KantorovichSym K X`. -/
theorem lipschitzWith_map_sym {K : ℕ} {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {M : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith M f) :
    LipschitzWith M (KantorovichSym.map (K := K) f) := by
  refine LipschitzWith.of_dist_le_mul fun φ φ' ↦ ?_
  by_cases hK : K = 0
  · subst hK; simp
  · have : NeZero K := ⟨hK⟩
    obtain ⟨u, u', hu, hu', huu'⟩ := exists_optimal_aligned_seqs φ φ'
    let fu : PiLp 1 (fun _ : Fin K ↦ Y) := WithLp.toLp 1 (fun i ↦ f (u i))
    let fu' : PiLp 1 (fun _ : Fin K ↦ Y) := WithLp.toLp 1 (fun i ↦ f (u' i))
    have hfu : acc K fu = φ.map f := by rw [← hu, KantorovichSym.map_acc]
    have hfu' : acc K fu' = φ'.map f := by rw [← hu', KantorovichSym.map_acc]
    have hdist : dist fu fu' ≤ (M : ℝ) * dist u u' := by
      rw [piLp_one_dist, piLp_one_dist, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hf.dist_le_mul (u i) (u' i)
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK)
    calc dist (φ.map f) (φ'.map f) ≤ dist fu fu' / (K : ℝ) := dist_le_of_acc_eq hfu hfu'
      _ ≤ ((M : ℝ) * dist u u') / (K : ℝ) := div_le_div_of_nonneg_right hdist hKpos.le
      _ = (M : ℝ) * (dist u u' / (K : ℝ)) := mul_div_assoc _ _ _
      _ = (M : ℝ) * dist φ φ' := by rw [huu']

/-- For $K > 0$, the accumulation map `acc K` is $(1 / K)$-Lipschitz. -/
theorem lipschitzWith_acc (K : ℕ) [NeZero K] (X : Type*) [PseudoMetricSpace X] :
    LipschitzWith (1 / (K : ℝ≥0)) (acc K (X := X)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  simpa [div_eq_inv_mul] using dist_le_of_acc_eq (φ := acc K u) (ψ := acc K v) rfl rfl

/-- For every $K \in \mathbb{N}$, the accumulation map `acc K` is $1$-Lipschitz (short). -/
theorem lipschitzWith_one_acc (K : ℕ) (X : Type*) [PseudoMetricSpace X] :
    LipschitzWith 1 (acc K (X := X)) := by
  by_cases hK : K = 0
  · subst hK; exact LipschitzWith.mk_one fun _ _ ↦ by simp
  · have : NeZero K := ⟨hK⟩
    exact (lipschitzWith_acc K X).weaken
      (one_div (K : ℝ≥0) ▸ inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hK))

/-- Exact $K$-scaling of the Kantorovich distance under the arrangement channel `arr`:
$d(\mathrm{arr}(\varphi), \mathrm{arr}(\psi)) = K \cdot d(\varphi, \psi)$. -/
theorem dist_arr {K : ℕ} {X : Type*} [MetricSpace X]
    (φ ψ : KantorovichSym K X) :
    dist (arr φ) (arr ψ) = (K : ℝ) * dist φ ψ := by
  by_cases hK : K = 0
  · subst hK; simp [Subsingleton.elim φ ψ]
  · have : NeZero K := ⟨hK⟩
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero hK)
    refine le_antisymm ?_ ?_
    · obtain ⟨u, v, hu, hv, huv⟩ := exists_aligned_seqs_mul K φ ψ
      rw [← hu, ← hv, arr_acc, arr_acc]
      have hperm := (FiniteProbMeasure.lipschitzWith_permChannel X K).dist_le_mul u v
      rw [hu, hv]
      simpa [huv] using hperm
    · have hpure : dist φ ψ = dist ((arr φ).map (acc K)) ((arr ψ).map (acc K)) := by
        rw [map_acc_arr, map_acc_arr]
        exact (FiniteProbMeasure.isometry_dirac.dist_eq φ ψ).symm
      have hmap :=
        (FiniteProbMeasure.lipschitzWith_map (lipschitzWith_acc K X)).dist_le_mul (arr φ) (arr ψ)
      rw [← hpure] at hmap
      have hmul := mul_le_mul_of_nonneg_left hmap hKpos.le
      have hrhs : (K : ℝ) * (((1 / (K : ℝ≥0) : ℝ≥0) : ℝ) * dist (arr φ) (arr ψ)) =
          dist (arr φ) (arr ψ) := by
        push_cast; rw [← mul_assoc, mul_one_div, div_self hKpos.ne', one_mul]
      exact hmul.trans_eq hrhs

/-- The arrangement channel `arr` is $K$-Lipschitz for every $K \in \mathbb{N}$. -/
theorem lipschitzWith_arr (K : ℕ) (X : Type*) [MetricSpace X] :
    LipschitzWith K (arr (K := K) (X := X)) :=
  LipschitzWith.of_dist_le_mul fun φ ψ ↦ by rw [dist_arr]; simp

/-- Frequentist learning on `acc K u` coincides with `FiniteProbMeasure.empiricalOfFn`. -/
theorem flrn_acc_eq_empiricalOfFn {K : ℕ} [NeZero K] {X : Type*}
    (u : PiLp 1 (fun _ : Fin K ↦ X)) :
    flrn (acc K u) = FiniteProbMeasure.empiricalOfFn (fun i ↦ u i) := by
  classical
  ext x
  rw [flrn_apply, count_acc, FiniteProbMeasure.empiricalOfFn_apply]

/-- Every distribution learned via `flrn` from a size-$K$ multiset ($K > 0$) is $K$-fractional. -/
theorem isFractional_flrn {K : ℕ} [NeZero K] {X : Type*} (φ : KantorovichSym K X) :
    (flrn φ).IsFractional K := by
  obtain ⟨u, rfl⟩ := acc_surjective K X φ
  rw [flrn_acc_eq_empiricalOfFn]
  exact FiniteProbMeasure.isFractional_empiricalOfFn _

/-- For $K > 0$, a distribution $\omega : \mathrm{FiniteProbMeasure}\,X$ is $K$-fractional if and
only if it lies in `Set.range (flrn (K := K))`. -/
theorem isFractional_iff_mem_range_flrn {K : ℕ} [NeZero K] {X : Type*}
    (ω : FiniteProbMeasure X) :
    ω.IsFractional K ↔ ω ∈ Set.range (flrn (K := K) (X := X)) := by
  rw [FiniteProbMeasure.isFractional_iff_exists_empiricalOfFn]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨acc K (WithLp.toLp 1 u), flrn_acc_eq_empiricalOfFn (WithLp.toLp 1 u)⟩
  · rintro ⟨φ, rfl⟩
    obtain ⟨u, rfl⟩ := acc_surjective K X φ
    exact ⟨fun i ↦ u i, (flrn_acc_eq_empiricalOfFn u).symm⟩

/-- Frequentist learning `flrn` is an isometry for $K > 0$. -/
theorem isometry_flrn (K : ℕ) [NeZero K] (X : Type*) [MetricSpace X] :
    Isometry (flrn (K := K) (X := X)) := by
  refine Isometry.of_dist_eq fun φ ψ ↦ le_antisymm
    (by simpa using (lipschitzWith_flrn K X).dist_le_mul φ ψ) ?_
  obtain ⟨u, rfl⟩ := acc_surjective K X φ
  obtain ⟨v, rfl⟩ := acc_surjective K X ψ
  rw [flrn_acc_eq_empiricalOfFn, flrn_acc_eq_empiricalOfFn]
  obtain ⟨σ, hσ⟩ := FiniteProbMeasure.exists_optimal_perm_empiricalOfFn (fun i ↦ u i) (fun i ↦ v i)
  rw [hσ]
  have hdist : dist u (WithLp.toLp 1 (fun i ↦ v (σ i))) = ∑ i : Fin K, dist (u i) (v (σ i)) :=
    piLp_one_dist u (WithLp.toLp 1 (fun i ↦ v (σ i)))
  rw [← hdist]
  exact dist_le_of_acc_eq rfl (acc_comp_perm K v σ)

/-- Exact distance preservation $d(\mathrm{flrn}(\varphi), \mathrm{flrn}(\psi)) = d(\varphi, \psi)$
for $K > 0$. -/
theorem dist_flrn {K : ℕ} [NeZero K] {X : Type*} [MetricSpace X]
    (φ ψ : KantorovichSym K X) :
    dist (flrn φ) (flrn ψ) = dist φ ψ :=
  (isometry_flrn K X).dist_eq φ ψ

/-- Simp-normal Wasserstein distance preservation for `flrn` ($K > 0$). -/
@[simp]
theorem wassersteinDist_flrn {K : ℕ} [NeZero K] {X : Type*} [MetricSpace X]
    (φ ψ : KantorovichSym K X) :
    (flrn φ).wassersteinDist (flrn ψ) = dist φ ψ := by
  rw [← FiniteProbMeasure.dist_def, dist_flrn]

/-- Scalar multiplication `nsmulSym n` on fixed-size multisets is an isometry for $n > 0$. -/
theorem isometry_nsmulSym (n : ℕ) [NeZero n] {K : ℕ} (X : Type*) [MetricSpace X] :
    Isometry (nsmulSym n (K := K) (X := X)) := by
  refine Isometry.of_dist_eq fun φ ψ ↦ ?_
  by_cases hK : K = 0
  · subst hK
    have hφψ : φ = ψ := Subsingleton.elim φ ψ
    subst hφψ; simp
  · have : NeZero K := ⟨hK⟩
    have : NeZero (n * K) := ⟨mul_ne_zero (NeZero.ne n) hK⟩
    rw [← dist_flrn (nsmulSym n φ) (nsmulSym n ψ), flrn_nsmulSym, flrn_nsmulSym, dist_flrn]

/-- Exact distance preservation $d(n \cdot \varphi, n \cdot \psi) = d(\varphi, \psi)$ for
$n > 0$. -/
@[simp]
theorem dist_nsmulSym (n : ℕ) [NeZero n] {K : ℕ} {X : Type*} [MetricSpace X]
    (φ ψ : KantorovichSym K X) :
    dist (nsmulSym n φ) (nsmulSym n ψ) = dist φ ψ :=
  (isometry_nsmulSym n X).dist_eq φ ψ

/-- Kleisli extension of `flrn` from distributions of size-$K$ multisets ($K > 0$) to
distributions on $X$ is $1$-Lipschitz (short). -/
theorem lipschitzWith_bind_flrn (K : ℕ) [NeZero K] (X : Type*) [MetricSpace X] :
    LipschitzWith 1 (fun μ : FiniteProbMeasure (KantorovichSym K X) ↦ μ.bind flrn) :=
  FiniteProbMeasure.lipschitzWith_bind (lipschitzWith_flrn K X)

/-- Frequentist retraction lower bound: if $\mu.\mathrm{bind}\,\mathrm{flrn} = \omega$ and
$\mu'.\mathrm{bind}\,\mathrm{flrn} = \omega'$ ($K > 0$), then $d(\omega, \omega') \le
d(\mu, \mu')$. -/
theorem dist_le_of_bind_flrn_eq_self {K : ℕ} [NeZero K] {X : Type*} [MetricSpace X]
    {μ μ' : FiniteProbMeasure (KantorovichSym K X)} {ω ω' : FiniteProbMeasure X}
    (hμ : μ.bind flrn = ω) (hμ' : μ'.bind flrn = ω') :
    dist ω ω' ≤ dist μ μ' := by
  rw [← hμ, ← hμ']
  simpa using (lipschitzWith_bind_flrn K X).dist_le_mul μ μ'

/-- Multiset frequentist retraction lower bound: if
$\mu.\mathrm{bind}\,\mathrm{flrn} = \mathrm{flrn}(\upsilon)$ and
$\mu'.\mathrm{bind}\,\mathrm{flrn} = \mathrm{flrn}(\upsilon')$ ($K, L > 0$), then
$d(\upsilon, \upsilon') \le d(\mu, \mu')$. -/
theorem dist_le_of_bind_flrn_eq_flrn {K L : ℕ} [NeZero K] [NeZero L] {X : Type*}
    [MetricSpace X] {μ μ' : FiniteProbMeasure (KantorovichSym K X)} {υ υ' : KantorovichSym L X}
    (hμ : μ.bind flrn = flrn υ) (hμ' : μ'.bind flrn = flrn υ') :
    dist υ υ' ≤ dist μ μ' := by
  rw [← dist_flrn υ υ']
  exact dist_le_of_bind_flrn_eq_self hμ hμ'

end

end Papers.arxiv_2405_18182
