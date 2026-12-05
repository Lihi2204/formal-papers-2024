module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingyao Xiong, "Generalizations of wreath
   product identities via Garsia-Gessel bijections", arXiv:2408.13941 (v1),
   https://arxiv.org/abs/2408.13941. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2408_13941/README.md. -/

public import Papers.arxiv_2408_13941.FirstBijection
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Compositions, Block Form of Colored Permutations, and Composition Generating Polynomials

This module formalizes Definitions 3.11, Proposition 3.13, Lemma 3.15, and Examples 3.12, 3.14,
3.16 of Tingyao Xiong's paper on wreath product identities under standard Lean axioms: the sequence
inversion statistic `seqInv`, weak compositions `CompList n` and composition-restricted colored
sequences `seqOfComp r n ns`, the block-form subset `GammaBlockSet O ns` and bijection
`blockBijection`, Gaussian $q$-multinomial coefficients `qMultinomial`, and the generating
polynomial `compGenPoly` with its order-invariant factorization
`compGenPoly_eq_prod_mul_qMultinomial`.

## Main declarations

* `seqInv`, `CompList`, `ColoredSeq.valCount`, `seqOfComp`, `example_3_12_witness`.
* `blockOffsets`, `blockIndex`, `GammaBlockSet`, `blockBijection`, `example_3_14_witness`.
* `qMultinomial`, `compGenPoly`, `compGenPoly_eq_bz`, `compGenPoly_eq_prod_mul_qMultinomial`,
  `example_3_16_witness`.

## Source correspondence

- `main.tex` (Section 3, lines 465--583):
  - `\label{inv(f) and col(f)}`: `seqInv`, `CompList`, `ColoredSeq.valCount`, `seqOfComp`.
  - `\label{composition 1}`: `example_3_12_witness`.
  - `\label{block form}`: `blockOffsets`, `GammaBlockSet`, `blockBijection`.
  - `\label{want to die}`: `example_3_14_witness`.
  - `\label{4.3}`: `qMultinomial`, `compGenPoly`, `compGenPoly_eq_bz`,
    `compGenPoly_eq_prod_mul_qMultinomial`.
  - `\label{die tomorrow}`: `example_3_16_witness`.

## Formalization Notes

None. -/

@[expose] public section

namespace Papers.arxiv_2408_13941

/-! ### Sequence inversion statistic and composition-restricted sequences -/

/-- Sequence inversion statistic $\mathrm{Inv}_{\mathcal{O}}(f) =
\mathrm{len}_{\mathcal{O}}(\gamma_{\mathcal{O}}(f))$ of `f : ColoredSeq r n`. -/
def seqInv {r n : ℕ} (O : LinearOrder (ColoredEntry r n)) (f : ColoredSeq r n) : ℕ :=
  len O (toColoredPerm O f)

/-- Explicit unfolding of `seqInv`. -/
theorem seqInv_def {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (f : ColoredSeq r n) : seqInv O f = len O (toColoredPerm O f) := rfl

/-- A weak composition $\underline{n} = (n_0, n_1, \dots, n_k)$ of $n$ into nonnegative parts. -/
abbrev CompList (n : ℕ) := {ns : List ℕ // ns.sum = n}

namespace ColoredSeq

/-- Multiplicity $\#\{i \in \mathrm{Fin}\ n \mid f_i = j\}$ of underlying value `j` in `f`. -/
def valCount {r n : ℕ} (f : ColoredSeq r n) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (f i).val = j).card

/-- Explicit unfolding of `ColoredSeq.valCount`. -/
theorem valCount_def {r n : ℕ} (f : ColoredSeq r n) (j : ℕ) :
    f.valCount j = (Finset.univ.filter fun i : Fin n ↦ (f i).val = j).card := rfl

/-- Sum of `f.valCount j` over `j ∈ Finset.range M` counts entries with value `< M`. -/
theorem sum_range_valCount {r n : ℕ} (f : ColoredSeq r n) (M : ℕ) :
    ∑ j ∈ Finset.range M, f.valCount j =
      (Finset.univ.filter fun i : Fin n ↦ (f i).val < M).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun i : Fin n ↦ (f i).val < M) (t := Finset.range M)
    (f := fun i : Fin n ↦ (f i).val)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [valCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
  exact ⟨fun h ↦ ⟨by rw [h]; exact hj, h⟩, fun h ↦ h.2⟩

/-- If `∑ j ∈ Finset.range M, f.valCount j = n`, then every entry of `f` has value `< M`. -/
theorem val_lt_of_sum_range_valCount_eq {r n : ℕ} {f : ColoredSeq r n} {M : ℕ}
    (h : ∑ j ∈ Finset.range M, f.valCount j = n) (i : Fin n) : (f i).val < M := by
  rw [sum_range_valCount] at h
  have hsub : Finset.univ.filter (fun k : Fin n ↦ (f k).val < M) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [h])
  have hi : i ∈ Finset.univ.filter (fun k : Fin n ↦ (f k).val < M) := by
    rw [hsub]
    exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

end ColoredSeq

/-- The set $\mathbb{N}_0^{r,n}(\underline{n})$ of $r$-colored sequences of length $n$ in which
each value $j$ appears with multiplicity $n_j$ (`0` for $j \ge \mathrm{length}(\underline{n})$). -/
def seqOfComp (r n : ℕ) (ns : List ℕ) : Set (ColoredSeq r n) :=
  {f : ColoredSeq r n |
    (∀ j : Fin ns.length, f.valCount j.val = ns[j]) ∧ ∀ j : ℕ, ns.length ≤ j → f.valCount j = 0}

/-- Membership characterization of `seqOfComp` when `ns.sum = n`. -/
theorem mem_seqOfComp_iff_of_sum_eq {r n : ℕ} {ns : List ℕ} (hsum : ns.sum = n)
    (f : ColoredSeq r n) :
    f ∈ seqOfComp r n ns ↔ ∀ j : Fin ns.length, f.valCount j.val = ns[j] := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hj ↦ ?_⟩⟩
  have hsum_vc : ∑ k ∈ Finset.range ns.length, f.valCount k = n := by
    rw [Finset.sum_range (fun k : ℕ ↦ f.valCount k), Finset.sum_congr rfl (fun k _ ↦ h k)]
    simp [Fin.sum_univ_getElem, hsum]
  rw [ColoredSeq.valCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  have := ColoredSeq.val_lt_of_sum_range_valCount_eq hsum_vc i
  omega

/-- Every sequence in `seqOfComp r n ns` has entries strictly bounded by `ns.length`. -/
theorem val_lt_length_of_mem_seqOfComp {r n : ℕ} {ns : List ℕ} {f : ColoredSeq r n}
    (hf : f ∈ seqOfComp r n ns) (i : Fin n) : (f i).val < ns.length := by
  by_contra hge
  have := hf.2 (f i).val (Nat.not_lt.mp hge)
  have : 0 < f.valCount (f i).val :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  omega

/-- Every sequence in `seqOfComp r n ns` satisfies `f.maxVal ≤ ns.length`. -/
theorem maxVal_le_length_of_mem_seqOfComp {r n : ℕ} {ns : List ℕ} {f : ColoredSeq r n}
    (hf : f ∈ seqOfComp r n ns) : f.maxVal ≤ ns.length :=
  ColoredSeq.maxVal_le_iff.mpr fun i ↦ (val_lt_length_of_mem_seqOfComp hf i).le

/-- Decidability of `seqOfComp` membership for sequences bounded in height by `ns.length`. -/
@[instance_reducible]
def decMemSeqOfComp {r n : ℕ} (ns : List ℕ)
    (f : {f : ColoredSeq r n // f.maxVal ≤ ns.length}) : Decidable (f.1 ∈ seqOfComp r n ns) :=
  decidable_of_iff
    ((∀ j : Fin ns.length, f.1.valCount j.val = ns[j]) ∧ f.1.valCount ns.length = 0) <| by
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ ?_⟩, fun h ↦ ⟨h.1, h.2 ns.length le_rfl⟩⟩
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact h2
    · rw [ColoredSeq.valCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      exact absurd (hi ▸ ColoredSeq.maxVal_le_iff.mp f.2 i) (Nat.not_le.mpr hlt)

/-- Finiteness of `{f : ColoredSeq r n // f ∈ seqOfComp r n ns}` via bounded-height embedding. -/
instance instFintypeSeqOfComp (r n : ℕ) (ns : List ℕ) :
    Fintype {f : ColoredSeq r n // f ∈ seqOfComp r n ns} :=
  @Fintype.ofEquiv
    {f : ColoredSeq r n // f ∈ seqOfComp r n ns}
    {f : {f : ColoredSeq r n // f.maxVal ≤ ns.length} // f.1 ∈ seqOfComp r n ns}
    (@Subtype.fintype {f : ColoredSeq r n // f.maxVal ≤ ns.length}
      (fun f ↦ f.1 ∈ seqOfComp r n ns) (decMemSeqOfComp ns) _)
    (Equiv.mk
      (fun f ↦ ⟨f.1.1, f.2⟩)
      (fun f ↦ ⟨⟨f.1, maxVal_le_length_of_mem_seqOfComp f.2⟩, f.2⟩)
      (fun _ ↦ rfl)
      (fun _ ↦ rfl))

/-- Concrete verification of composition membership for $r = 3$, $n = 6$, and
$\underline{6} = (3, 2, 1)$ on $f = (1^2, 0, 2^1, 1, 0, 0)$ and $g = (0, 1^1, 0, 2^2, 1, 0)$. -/
theorem example_3_12_witness :
    let ns : CompList 6 := ⟨[3, 2, 1], rfl⟩
    let f : ColoredSeq 3 6 := ![⟨1, 2, by decide⟩, ColoredNat.zero, ⟨2, 1, by decide⟩,
      ⟨1, 0, by decide⟩, ColoredNat.zero, ColoredNat.zero]
    let g : ColoredSeq 3 6 := ![ColoredNat.zero, ⟨1, 1, by decide⟩, ColoredNat.zero,
      ⟨2, 2, by decide⟩, ⟨1, 0, by decide⟩, ColoredNat.zero]
    f ∈ seqOfComp 3 6 ns.1 ∧ g ∈ seqOfComp 3 6 ns.1 := by
  intro ns f g
  refine ⟨(mem_seqOfComp_iff_of_sum_eq ns.2 f).mpr fun j ↦ ?_,
    (mem_seqOfComp_iff_of_sum_eq ns.2 g).mpr fun j ↦ ?_⟩ <;> fin_cases j <;> decide

/-! ### Block decomposition of colored permutations -/

/-- Starting index $\sum_{i < j} n_i$ of block `j` in a composition list `ns`. -/
def blockOffsets (ns : List ℕ) (j : Fin ns.length) : ℕ := (ns.take j.val).sum

/-- Explicit unfolding of `blockOffsets`. -/
theorem blockOffsets_def (ns : List ℕ) (j : Fin ns.length) :
    blockOffsets ns j = (ns.take j.val).sum := rfl

@[simp, grind =]
theorem blockOffsets_zero (ns : List ℕ) (h : 0 < ns.length) : blockOffsets ns ⟨0, h⟩ = 0 := rfl

/-- End index `blockOffsets ns j + ns[j]` equals `(ns.take (j.val + 1)).sum`. -/
theorem blockOffsets_add_getElem (ns : List ℕ) (j : Fin ns.length) :
    blockOffsets ns j + ns[j] = (ns.take (j.val + 1)).sum := by
  rw [blockOffsets_def, List.take_add_one, List.sum_append]
  simp

theorem sum_take_mono (ns : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    (ns.take a).sum ≤ (ns.take b).sum := by
  induction ns generalizing a b with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.take_succ_cons, List.sum_cons]
        exact Nat.add_le_add_left (ih (Nat.le_of_succ_le_succ hab)) x

/-- Monotonicity bound: for `j₁ < j₂`, the end of block `j₁` is `≤` the start of block `j₂`. -/
theorem blockOffsets_add_le_of_lt (ns : List ℕ) {j₁ j₂ : Fin ns.length} (hlt : j₁ < j₂) :
    blockOffsets ns j₁ + ns[j₁] ≤ blockOffsets ns j₂ := by
  rw [blockOffsets_add_getElem, blockOffsets_def]
  exact sum_take_mono ns hlt

/-- Recursive auxiliary function mapping an index `k : ℕ` to its block index in `ns : List ℕ`. -/
def blockIndexAux : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: tail, k => if k < a then 0 else blockIndexAux tail (k - a) + 1

/-- Upper bound `blockIndexAux ns k < ns.length` when `k < ns.sum`. -/
theorem blockIndexAux_lt_length :
    ∀ (ns : List ℕ) (k : ℕ), k < ns.sum → blockIndexAux ns k < ns.length
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | a :: tail, k, hk => by
    simp only [blockIndexAux, List.length_cons]
    split_ifs with hka
    · exact Nat.zero_lt_succ _
    · simp only [List.sum_cons] at hk
      exact Nat.succ_lt_succ (blockIndexAux_lt_length tail (k - a) (by omega))

private theorem blockIndexAux_spec : ∀ (ns : List ℕ) (k : ℕ) (hk : k < ns.sum),
      let idx : Fin ns.length := ⟨blockIndexAux ns k, blockIndexAux_lt_length ns k hk⟩
      blockOffsets ns idx ≤ k ∧ k < blockOffsets ns idx + ns[idx]
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | a :: tail, k, hk => by
    simp only [blockIndexAux]
    split_ifs with hka
    · exact ⟨Nat.zero_le k, by simpa [blockOffsets_def] using hka⟩
    · simp only [List.sum_cons] at hk
      have ih := blockIndexAux_spec tail (k - a) (by omega)
      dsimp only at ih ⊢
      simp only [blockOffsets_def, List.take_succ_cons, List.sum_cons,
        Fin.getElem_fin, List.getElem_cons_succ] at ih ⊢
      omega

/-- The unique block index `j : Fin ns.1.length` containing position `k : Fin n`. -/
def blockIndex {n : ℕ} (ns : CompList n) (k : Fin n) : Fin ns.1.length :=
  ⟨blockIndexAux ns.1 k.val, blockIndexAux_lt_length ns.1 k.val (ns.2.symm ▸ k.isLt)⟩

/-- Position `k` lies within
`[blockOffsets ns.1 (blockIndex ns k),
blockOffsets ns.1 (blockIndex ns k) + ns.1[blockIndex ns k])`. -/
theorem blockOffsets_le_and_lt {n : ℕ} (ns : CompList n) (k : Fin n) :
    blockOffsets ns.1 (blockIndex ns k) ≤ k.val ∧
      k.val < blockOffsets ns.1 (blockIndex ns k) + ns.1[blockIndex ns k] :=
  blockIndexAux_spec ns.1 k.val (ns.2.symm ▸ k.isLt)

/-- Uniqueness of the block containing `k : Fin n`. -/
theorem blockIndex_eq_of_mem {n : ℕ} (ns : CompList n) (k : Fin n) (j : Fin ns.1.length)
    (hlo : blockOffsets ns.1 j ≤ k.val) (hhi : k.val < blockOffsets ns.1 j + ns.1[j]) :
    blockIndex ns k = j := by
  rcases lt_trichotomy (blockIndex ns k) j with hlt | rfl | hgt
  · have := blockOffsets_add_le_of_lt ns.1 hlt
    have := (blockOffsets_le_and_lt ns k).2
    omega
  · rfl
  · have := blockOffsets_add_le_of_lt ns.1 hgt
    have := (blockOffsets_le_and_lt ns k).1
    omega

/-- Monotonicity of `blockIndex ns`. -/
theorem monotone_blockIndex {n : ℕ} (ns : CompList n) : Monotone (blockIndex ns) := by
  intro a b hab
  by_contra hlt
  rw [not_le] at hlt
  have := blockOffsets_add_le_of_lt ns.1 hlt
  have := (blockOffsets_le_and_lt ns a).1
  have := (blockOffsets_le_and_lt ns b).2
  exact absurd (Fin.le_def.mp hab) (by omega)

/-- Cardinality of block `j` in `Fin n` equals `ns.1[j]`. -/
theorem card_filter_blockIndex_eq {n : ℕ} (ns : CompList n) (j : Fin ns.1.length) :
    (Finset.univ.filter fun k : Fin n ↦ blockIndex ns k = j).card = ns.1[j] := by
  symm
  rw [← Fintype.card_fin ns.1[j]]
  refine Finset.card_bij (s := (Finset.univ : Finset (Fin ns.1[j])))
    (t := Finset.univ.filter fun k : Fin n ↦ blockIndex ns k = j)
    (fun d _ ↦ (⟨blockOffsets ns.1 j + d.val, by
      have hsum := sum_take_mono ns.1 (Nat.succ_le_of_lt j.isLt)
      rw [List.take_length, ← blockOffsets_add_getElem, ns.2] at hsum
      omega⟩ : Fin n))
    (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      blockIndex_eq_of_mem ns _ j (Nat.le_add_right _ _) (Nat.add_lt_add_left d.isLt _)⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    (fun k hk ↦ by
      have hmem := (Finset.mem_filter.mp hk).2
      have hlo := (blockOffsets_le_and_lt ns k).1
      have hhi := (blockOffsets_le_and_lt ns k).2
      simp only [hmem] at hlo hhi
      exact ⟨⟨k.val - blockOffsets ns.1 j, by omega⟩, Finset.mem_univ _,
        Fin.ext (Nat.add_sub_cancel' hlo)⟩)

/-- The block-form subset $\Gamma_{\underline{n}} \subseteq \mathfrak{G}(r, n)$: block `0` consists
of color-`0` entries, and within every block `j` the colored entries strictly increase under `O`. -/
def GammaBlockSet {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (ns : CompList n) : Set (ColoredPerm r n) :=
  {γ : ColoredPerm r n |
    (∀ k : Fin n, (blockIndex ns k).val = 0 → (γ.colorVec k).val = 0) ∧
      ∀ a b : Fin n, blockIndex ns a = blockIndex ns b → a < b → O.lt (γ.entry a) (γ.entry b)}

/-- Decidability of `γ ∈ GammaBlockSet O ns`. -/
instance instDecidableMemGammaBlockSet {r n : ℕ}
    (O : LinearOrder (ColoredEntry r n)) (ns : CompList n) (γ : ColoredPerm r n) :
    Decidable (γ ∈ GammaBlockSet O ns) :=
  @instDecidableAnd _ _ Fintype.decidableForallFintype Fintype.decidableForallFintype

private theorem card_val_lt_eq_sum_take {r n : ℕ} (O : LinearOrder (ColoredEntry r n))
    (ns : CompList n) {f : ColoredSeq r n} (hf : f ∈ seqOfComp r n ns.1)
    (b : ℕ) (hb : b ≤ ns.1.length) :
    (Finset.univ.filter fun i : Fin n ↦ (f ((toColoredPerm O f).perm i)).val < b).card =
      (ns.1.take b).sum := by
  let γ := toColoredPerm O f
  rw [Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun i : Fin n ↦ (f (γ.perm i)).val < b) (t := Finset.range b)
      (f := fun i : Fin n ↦ (f (γ.perm i)).val)
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2),
    Finset.sum_range (fun m : ℕ ↦
      ((Finset.univ.filter fun i : Fin n ↦ (f (γ.perm i)).val < b).filter
        fun i : Fin n ↦ (f (γ.perm i)).val = m).card)]
  have hsum_take : (ns.1.take b).sum = ∑ m : Fin b, ns.1[m.val]'(Nat.lt_of_lt_of_le m.isLt hb) := by
    have hlen : (ns.1.take b).length = b := List.length_take_of_le hb
    rw [← Fin.sum_univ_getElem (ns.1.take b)]
    refine Finset.sum_bij (fun (a : Fin (ns.1.take b).length) _ ↦ (⟨a.val, by omega⟩ : Fin b))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (@congrArg (Fin b) ℕ _ _ Fin.val h))
      (fun m _ ↦ ⟨⟨m.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ by simp)
  rw [hsum_take]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hperm_cnt :
      (Finset.univ.filter fun i : Fin n ↦ (f (γ.perm i)).val = m.val).card = f.valCount m.val :=
    Finset.card_bij (fun i _ ↦ γ.perm i)
      (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ γ.perm.injective h)
      (fun _ hx ↦ ⟨γ.perm.symm _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hx).2⟩, by simp⟩)
  have hfj : f.valCount m.val = ns.1[m.val] := hf.1 ⟨m.val, Nat.lt_of_lt_of_le m.isLt hb⟩
  rw [← hperm_cnt.trans hfj]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ m.isLt, h⟩⟩

/-- Value-to-block correspondence for `toColoredPerm O f` on `seqOfComp r n ns.1`. -/
theorem val_eq_blockIndex_of_toColoredPerm {r n : ℕ}
    (O : LinearOrder (ColoredEntry r n)) (ns : CompList n) {f : ColoredSeq r n}
    (hf : f ∈ seqOfComp r n ns.1) (k : Fin n) :
    (f ((toColoredPerm O f).perm k)).val = (blockIndex ns k).val := by
  let γ := toColoredPerm O f
  let j : Fin ns.1.length := ⟨(f (γ.perm k)).val, val_lt_length_of_mem_seqOfComp hf (γ.perm k)⟩
  suffices hblk : blockIndex ns k = j from congrArg Fin.val hblk.symm
  refine blockIndex_eq_of_mem ns k j ?_ ?_
  · have hsub : (Finset.univ.filter fun i : Fin n ↦ (f (γ.perm i)).val < j.val) ⊆ Finset.Iio k := by
      intro i hi
      rw [Finset.mem_Iio]
      by_contra hge
      have hmono : (f (γ.perm k)).val ≤ (f (γ.perm i)).val :=
        monotone_val_toColoredPerm O f (Nat.not_lt.mp hge)
      have := (Finset.mem_filter.mp hi).2
      dsimp only [j] at *
      omega
    have hle := Finset.card_le_card hsub
    rw [card_val_lt_eq_sum_take O ns hf j.val j.isLt.le, Fin.card_Iio] at hle
    exact hle
  · have hsub :
        Finset.Iic k ⊆ Finset.univ.filter fun i : Fin n ↦ (f (γ.perm i)).val < j.val + 1 := by
      intro i hi
      rw [Finset.mem_filter]
      have hmono : (f (γ.perm i)).val ≤ (f (γ.perm k)).val :=
        monotone_val_toColoredPerm O f (Finset.mem_Iic.mp hi)
      dsimp only [j] at *
      exact ⟨Finset.mem_univ _, by omega⟩
    have hle := Finset.card_le_card hsub
    rw [card_val_lt_eq_sum_take O ns hf (j.val + 1) (Nat.succ_le_of_lt j.isLt),
      ← blockOffsets_add_getElem, Fin.card_Iic] at hle
    omega

/-- The block-form bijection
$\Phi : \mathbb{N}_0^{r,n}(\underline{n}) \simeq \Gamma_{\underline{n}}$
sending $f \mapsto \gamma_{\mathcal{O}}(f)$. -/
noncomputable def blockBijection {r n : ℕ}
    (O : LinearOrder (ColoredEntry r n)) (ns : CompList n) :
    {f : ColoredSeq r n // f ∈ seqOfComp r n ns.1} ≃
      {γ : ColoredPerm r n // γ ∈ GammaBlockSet O ns} where
  toFun f :=
    ⟨toColoredPerm O f.1,
      ⟨fun k hk ↦ (f.1 ((toColoredPerm O f.1).perm k)).color_eq_zero_of_val_eq_zero
        ((val_eq_blockIndex_of_toColoredPerm O ns f.2 k).trans hk),
      fun a b hblk hab ↦ lt_entry_toColoredPerm_of_val_eq O f.1 hab <| by
        rw [val_eq_blockIndex_of_toColoredPerm O ns f.2 a,
          val_eq_blockIndex_of_toColoredPerm O ns f.2 b, hblk]⟩⟩
  invFun γ :=
    ⟨fun i : Fin n ↦ ⟨(blockIndex ns (γ.1.perm.symm i)).val, γ.1.colorVec (γ.1.perm.symm i),
          fun hm ↦ γ.2.1 (γ.1.perm.symm i) hm⟩,
      (mem_seqOfComp_iff_of_sum_eq ns.2 _).mpr fun j ↦ by
        rw [ColoredSeq.valCount_def]
        have hcard : (Finset.univ.filter fun i : Fin n ↦
              (blockIndex ns (γ.1.perm.symm i)).val = j.val).card =
              (Finset.univ.filter fun k : Fin n ↦ blockIndex ns k = j).card :=
          Finset.card_bij (fun i _ ↦ γ.1.perm.symm i)
            (fun _ hi ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Fin.ext (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ _ _ h ↦ γ.1.perm.symm.injective h)
            (fun _ hk ↦ ⟨γ.1.perm _, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by simpa using congrArg Fin.val (Finset.mem_filter.mp hk).2⟩,
              by simp⟩)
        exact hcard.trans (card_filter_blockIndex_eq ns j)⟩
  left_inv f := by
    ext i
    · simpa using (val_eq_blockIndex_of_toColoredPerm O ns f.2
        ((toColoredPerm O f.1).perm.symm i)).symm
    · simp
  right_inv γ := by
    apply Subtype.ext
    rw [toColoredPerm_eq_iff]
    refine ⟨fun _ ↦ by simp, fun a b hab ↦ ?_, fun a b hab hval ↦ ?_⟩
    · dsimp only
      simp only [Equiv.symm_apply_apply]
      exact Fin.le_def.mp (monotone_blockIndex ns hab)
    · dsimp only at hval
      simp only [Equiv.symm_apply_apply] at hval
      exact γ.2.2 a b (Fin.ext hval) hab

/-- Application formula for `blockBijection`. -/
@[simp, grind =]
theorem blockBijection_apply_val {r n : ℕ}
    (O : LinearOrder (ColoredEntry r n)) (ns : CompList n)
    (f : {f : ColoredSeq r n // f ∈ seqOfComp r n ns.1}) :
    (blockBijection O ns f).1 = toColoredPerm O f.1 := rfl

/-- Concrete verification of `blockBijection` for $r = 3$, $n = 6$, $\underline{n} = (2, 2, 2)$,
$\gamma = (3, 6, 1^2, 4^1, 5^1, 2)$, and $f = (1^2, 2, 0, 1^1, 2^1, 0)$ under A-R ordering. -/
theorem example_3_14_witness :
    let ns : CompList 6 := ⟨[2, 2, 2], rfl⟩
    let γ : ColoredPerm 3 6 :=
      ⟨mkPermFin ![2, 5, 0, 3, 4, 1] ![2, 5, 0, 3, 4, 1] (by decide) (by decide),
        ![0, 0, 2, 1, 1, 0]⟩
    let f : ColoredSeq 3 6 := ![⟨1, 2, by decide⟩, ⟨2, 0, by decide⟩, ColoredNat.zero,
      ⟨1, 1, by decide⟩, ⟨2, 1, by decide⟩, ColoredNat.zero]
    have hγ : γ ∈ GammaBlockSet (arLinearOrder 3 6) ns := by decide
    have hf : f ∈ seqOfComp 3 6 ns.1 :=
      (mem_seqOfComp_iff_of_sum_eq ns.2 f).mpr fun j ↦ by fin_cases j <;> decide
    blockBijection (arLinearOrder 3 6) ns ⟨f, hf⟩ = ⟨γ, hγ⟩ ∧
      (blockBijection (arLinearOrder 3 6) ns).symm ⟨γ, hγ⟩ = ⟨f, hf⟩ := by
  intro ns γ f hγ hf
  have hperm_eq : toColoredPerm (arLinearOrder 3 6) f = γ := by
    rw [toColoredPerm_eq_iff]
    refine ⟨fun k ↦ by fin_cases k <;> decide,
      fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide,
      fun a b hab hval ↦ by
        fin_cases a <;> fin_cases b <;>
          first | exact absurd hab (by decide) | exact absurd hval (by decide) | decide⟩
  have hfwd : blockBijection (arLinearOrder 3 6) ns ⟨f, hf⟩ = ⟨γ, hγ⟩ := Subtype.ext hperm_eq
  exact ⟨hfwd, (Equiv.symm_apply_eq _).mpr hfwd.symm⟩

/-! ### Gaussian $q$-multinomial coefficients -/

/-- Recursive Gaussian $p$-multinomial coefficient $\begin{bmatrix} n \\ n_0, \dots, n_k
\end{bmatrix}_p$ in a commutative ring `A`, defined via `QAnalogue.qBinom`. -/
def qMultinomial {A : Type*} [CommRing A] (p : A) : List ℕ → A
  | [] => 1
  | m :: ms => QAnalogue.qBinom p (m + ms.sum) m * qMultinomial p ms

/-- Explicit structural unfolding of `qMultinomial`. -/
lemma qMultinomial_def {A : Type*} [CommRing A] (p : A) (ns : List ℕ) :
    qMultinomial p ns =
      match ns with
      | [] => 1
      | m :: ms => QAnalogue.qBinom p (m + ms.sum) m * qMultinomial p ms := by
  cases ns <;> rfl

@[simp, grind =]
lemma qMultinomial_nil {A : Type*} [CommRing A] (p : A) : qMultinomial p [] = 1 := rfl

@[simp, grind =]
lemma qMultinomial_cons {A : Type*} [CommRing A] (p : A) (m : ℕ) (ms : List ℕ) :
    qMultinomial p (m :: ms) = QAnalogue.qBinom p (m + ms.sum) m * qMultinomial p ms := rfl

@[grind =]
lemma qMultinomial_singleton {A : Type*} [CommRing A] (p : A) (m : ℕ) :
    qMultinomial p [m] = 1 := by simp

/-- Ring homomorphisms commute with `qMultinomial`. -/
lemma map_qMultinomial {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (p : A)
    (ns : List ℕ) : f (qMultinomial p ns) = qMultinomial (f p) ns := by
  induction ns with
  | nil => simp
  | cons m ms ih => simp [QAnalogue.map_qBinom, ih]

/-- Cleared-denominator $p$-factorial identity
$\begin{bmatrix} n \\ n_0, \dots, n_k \end{bmatrix}_p \prod_{i=0}^k [n_i]_p! = [n]_p!$. -/
theorem qMultinomial_mul_prod_qFactorial {A : Type*} [CommRing A] (p : A) (ns : List ℕ) :
    qMultinomial p ns * (ns.map (QAnalogue.qFactorial p)).prod =
      QAnalogue.qFactorial p ns.sum := by
  induction ns with
  | nil => simp
  | cons m ms ih =>
    simp only [qMultinomial_cons, List.map_cons, List.prod_cons, List.sum_cons]
    have hsub : m + ms.sum - m = ms.sum := Nat.add_sub_cancel_left m ms.sum
    calc
      QAnalogue.qBinom p (m + ms.sum) m * qMultinomial p ms *
          (QAnalogue.qFactorial p m * (ms.map (QAnalogue.qFactorial p)).prod)
        = QAnalogue.qBinom p (m + ms.sum) m * QAnalogue.qFactorial p m *
            (qMultinomial p ms * (ms.map (QAnalogue.qFactorial p)).prod) := by ring
      _ = QAnalogue.qBinom p (m + ms.sum) m * QAnalogue.qFactorial p m *
            QAnalogue.qFactorial p ms.sum := by rw [ih]
      _ = QAnalogue.qFactorial p (m + ms.sum) := by
            simpa [hsub] using
              QAnalogue.qBinom_mul_qFactorial_mul_qFactorial p (Nat.le_add_right m ms.sum)

/-- Ordinary multinomial coefficient on a list of nonnegative parts. -/
def natMultinomial : List ℕ → ℕ
  | [] => 1
  | m :: ms => Nat.choose (m + ms.sum) m * natMultinomial ms

/-- Specialization of `qMultinomial` at $p = 1$ recovers `natMultinomial`. -/
@[simp, grind =]
theorem qMultinomial_one_left {A : Type*} [CommRing A] (ns : List ℕ) :
    qMultinomial (1 : A) ns = (natMultinomial ns : A) := by
  induction ns with
  | nil => simp [natMultinomial]
  | cons m ms ih => simp [natMultinomial, QAnalogue.qBinom_one_left, ih]

/-- When `ns.sum = 0`, `qMultinomial p ns = 1`. -/
theorem qMultinomial_eq_one_of_sum_eq_zero {A : Type*} [CommRing A] (p : A) {ns : List ℕ}
    (hsum : ns.sum = 0) : qMultinomial p ns = 1 := by
  induction ns with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.sum_cons] at hsum
    have hm : m = 0 := by omega
    subst hm
    simp [ih (by omega)]

theorem sum_list_set_sub_one :
    ∀ (ns : List ℕ) (i : ℕ) (hi : i < ns.length), 0 < ns[i]'hi →
      (ns.set i ((ns[i]'hi) - 1)).sum + 1 = ns.sum
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, hpos => by
    simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero] at hpos ⊢
    omega
  | _ :: ms, i + 1, hi, hpos => by
    simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ] at hpos ⊢
    have ih := sum_list_set_sub_one ms i (Nat.lt_of_succ_lt_succ hi) hpos
    omega

private lemma sum_filter_pos_cons {M : Type*} [AddCommMonoid M] (a : ℕ) (ms : List ℕ)
    (g : Fin (a :: ms).length → M) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin (a :: ms).length ↦ 0 < (a :: ms)[t]), g t) =
      (if 0 < a then g 0 else 0) +
        ∑ u ∈ Finset.univ.filter (fun u : Fin ms.length ↦ 0 < ms[u]), g u.succ := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fin.sum_univ_succ (f := fun t : Fin (a :: ms).length ↦ if 0 < (a :: ms)[t] then g t else 0)

private def pascalExp (isRight : Bool) (ns : List ℕ) (t : ℕ) : ℕ :=
  if isRight then (ns.drop (t + 1)).sum else (ns.take t).sum

private theorem qMultinomial_pascal_aux {A : Type*} [CommRing A] (isRight : Bool) (p : A)
    (ns : List ℕ) (hpos : 0 < ns.sum) :
    qMultinomial p ns =
      ∑ t ∈ Finset.univ.filter (fun t : Fin ns.length ↦ 0 < ns[t]),
        p ^ pascalExp isRight ns t.val * qMultinomial p (ns.set t.val (ns[t] - 1)) := by
  induction ns with
  | nil => simp at hpos
  | cons a ms ih =>
    rw [sum_filter_pos_cons]
    simp only [List.sum_cons] at hpos
    rcases Nat.eq_zero_or_pos ms.sum with hms0 | hms_pos
    · have ha_pos : 0 < a := by omega
      have htail0 :
          (∑ u ∈ Finset.univ.filter (fun u : Fin ms.length ↦ 0 < ms[u]),
            p ^ pascalExp isRight (a :: ms) u.succ.val *
              qMultinomial p ((a :: ms).set u.succ.val ((a :: ms)[u.succ] - 1))) = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have h1 : 0 < ms[u.val] := (Finset.mem_filter.mp hu).2
          have h2 := List.le_sum_of_mem (List.getElem_mem u.isLt)
          omega
      rw [htail0, add_zero, ite_eq_left_iff.mpr (fun h ↦ absurd ha_pos h)]
      simp [pascalExp, hms0, qMultinomial_eq_one_of_sum_eq_zero p hms0]
    · rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl 0)), zero_add,
          qMultinomial_cons, zero_add, QAnalogue.qBinom_zero_right, one_mul, ih hms_pos]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        cases isRight <;> simp [pascalExp, qMultinomial_cons]
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
        obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hms_pos.ne'
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_lt_succ d) h)]
        have hcongr :
            (∑ u ∈ Finset.univ.filter (fun u : Fin ms.length ↦ 0 < ms[u]),
              p ^ pascalExp isRight ((d + 1) :: ms) u.succ.val *
                qMultinomial p (((d + 1) :: ms).set u.succ.val (((d + 1) :: ms)[u.succ] - 1))) =
            (if isRight then 1 else p ^ (d + 1)) * QAnalogue.qBinom p (d + 1 + s) (d + 1) *
              ∑ u ∈ Finset.univ.filter (fun u : Fin ms.length ↦ 0 < ms[u]),
                p ^ pascalExp isRight ms u.val * qMultinomial p (ms.set u.val (ms[u] - 1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hs_eq := sum_list_set_sub_one ms u.val u.isLt (Finset.mem_filter.mp hu).2
          change (ms.set u.val (ms[u.val] - 1)).sum + 1 = ms.sum at hs_eq
          have hset_sum : (ms.set u.val (ms[u.val] - 1)).sum = s := by omega
          cases isRight <;>
            simp [pascalExp, Fin.getElem_fin, List.set_cons_succ, qMultinomial_cons,
              hset_sum, pow_add] <;> ring
        rw [hcongr, ← ih hms_pos]
        have hset0 : ((d + 1) :: ms).set 0 (((d + 1) :: ms)[(0 : Fin ((d + 1) :: ms).length)] - 1) =
            d :: ms := by simp
        have hqm0 : qMultinomial p (d :: ms) =
            QAnalogue.qBinom p (d + s + 1) d * qMultinomial p ms := by
          rw [qMultinomial_cons, hs, show d + (s + 1) = d + s + 1 by omega]
        have hqm_lhs : qMultinomial p ((d + 1) :: ms) =
            QAnalogue.qBinom p (d + s + 2) (d + 1) * qMultinomial p ms := by
          rw [qMultinomial_cons, hs, show d + 1 + (s + 1) = d + s + 2 by omega]
        simp only [Fin.val_zero]
        rw [hset0, hqm0, hqm_lhs]
        cases isRight
        · have hexp0 : pascalExp false ((d + 1) :: ms) 0 = 0 := rfl
          rw [hexp0, pow_zero, one_mul, show d + s + 2 = (d + s + 1) + 1 by omega,
            QAnalogue.qBinom_succ_succ p (d + s + 1) d, show d + s + 1 = d + 1 + s by omega]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ring
        · have hexp1 : pascalExp true ((d + 1) :: ms) 0 = s + 1 := by
            simp [pascalExp, List.drop_succ_cons, hs]
          have hsub : (d + s + 1) - d = s + 1 := by omega
          rw [hexp1, show d + s + 2 = (d + s + 1) + 1 by omega,
            QAnalogue.qBinom_succ_succ' p (d + s + 1) d, hsub,
            show d + s + 1 = d + 1 + s by omega]
          simp only [↓reduceIte]
          ring

/-- Right-to-left $p$-Pascal recurrence for `qMultinomial`. -/
theorem qMultinomial_pascal_right {A : Type*} [CommRing A] (p : A) (ns : List ℕ)
    (hpos : 0 < ns.sum) :
    qMultinomial p ns =
      ∑ t ∈ Finset.univ.filter (fun t : Fin ns.length ↦ 0 < ns[t]),
        p ^ (ns.drop (t.val + 1)).sum * qMultinomial p (ns.set t.val (ns[t] - 1)) :=
  qMultinomial_pascal_aux true p ns hpos

/-- Left-to-right $p$-Pascal recurrence for `qMultinomial`. -/
theorem qMultinomial_pascal_left {A : Type*} [CommRing A] (p : A) (ns : List ℕ)
    (hpos : 0 < ns.sum) :
    qMultinomial p ns =
      ∑ t ∈ Finset.univ.filter (fun t : Fin ns.length ↦ 0 < ns[t]),
        p ^ (ns.take t.val).sum * qMultinomial p (ns.set t.val (ns[t] - 1)) :=
  qMultinomial_pascal_aux false p ns hpos

end Papers.arxiv_2408_13941
