module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Binghui Peng, Hongxun Wu,
   "Theoretical limitations of multi-layer Transformer", arXiv:2412.02975,
   https://arxiv.org/abs/2412.02975. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02975.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Layered Symmetric Circuits, Bin-Packing Schedule & Key-Retrieval Primitives (Appendix B)

This module defines the layered symmetric Boolean circuit model and helper primitives used in
Appendix B of Chen–Peng–Wu (`arXiv:2412.02975`) to simulate constant-depth symmetric circuits by
non-uniform encoder-only Transformers:

- **Layered Symmetric Circuits**: `prevLayerWidth`, `LayeredSymCircuit`,
  `LayeredSymCircuit.layerWidth`, `LayeredSymCircuit.evalLayer`, `LayeredSymCircuit.eval`,
  `LayeredSymCircuit.wireCount`, and `NonUniformEncoderSolvesCircuit`.
- **Greedy Bin Packing & Layer Schedule**: `LayerSchedule`, `buildLayerSchedule`, and
  `LayerSchedule.permutePos`, which pack small-fan-in gates (`w ≤ H`) and spread large-fan-in gates
  (`w > H`) into at most `n` token positions for `H = 5 * s / n + 1`.
- **ReLU Indicator & Constant-Key Attention Heads**: `piecewiseIndicator_eq`, `natBits`,
  `mkConstKeyHead`, `mulVec_V_mkConstKeyHead`, and `attnScore_mkConstKeyHead`.
-/

public section

namespace Papers.arxiv_2412_02975

/-! ## Layered Symmetric Boolean Circuits (Appendix B) -/

/-- Width of the layer immediately preceding layer `ℓ` in an `L`-layer circuit on `n` inputs. -/
@[expose] def prevLayerWidth {L : ℕ} (n : ℕ) (numGates : Fin L → ℕ) (ℓ : Fin L) : ℕ :=
  if h : ℓ.val = 0 then n else numGates ⟨ℓ.val - 1, by omega⟩

theorem prevLayerWidth_zero {L : ℕ} (n : ℕ) (numGates : Fin L → ℕ) {ℓ : Fin L}
    (h0 : ℓ.val = 0) : prevLayerWidth n numGates ℓ = n := by
  simp [prevLayerWidth, h0]

theorem prevLayerWidth_ne_zero {L : ℕ} (n : ℕ) (numGates : Fin L → ℕ) {ℓ : Fin L}
    (h0 : ℓ.val ≠ 0) : prevLayerWidth n numGates ℓ = numGates ⟨ℓ.val - 1, by omega⟩ := by
  simp [prevLayerWidth, h0]

/-- A depth-`L` layered symmetric Boolean circuit on `n` binary inputs. Each layer `ℓ` has
`numGates ℓ > 0` gates; gate `g` has `fanIn ℓ g ≥ 1` incoming wires from the previous layer and
computes a symmetric Boolean function `sym ℓ g` depending only on the Hamming weight (number of
`1`s) of its incoming wire values. Gate `0` of the final layer is the circuit output. -/
structure LayeredSymCircuit (n L : ℕ) where
  /-- Number of gates in each layer `ℓ : Fin L`. -/
  numGates : Fin L → ℕ
  /-- Every layer has at least one gate. -/
  hnumGates : ∀ ℓ : Fin L, 0 < numGates ℓ
  /-- Fan-in (number of incoming wires) of gate `g` in layer `ℓ`. -/
  fanIn : (ℓ : Fin L) → Fin (numGates ℓ) → ℕ
  /-- Every gate has at least one incoming wire. -/
  hfanIn : ∀ (ℓ : Fin L) (g : Fin (numGates ℓ)), 1 ≤ fanIn ℓ g
  /-- Incoming wire list of gate `g` in layer `ℓ`, pointing into the preceding layer. -/
  wires : (ℓ : Fin L) → (g : Fin (numGates ℓ)) →
    Fin (fanIn ℓ g) → Fin (prevLayerWidth n numGates ℓ)
  /-- Symmetric Boolean truth table `f : ℕ → Bool` applied to the sum of incoming wire bits. -/
  sym : (ℓ : Fin L) → (g : Fin (numGates ℓ)) → ℕ → Bool

/-- Width of level `k` (`k = 0` is the input layer of width `n`; `1 ≤ k ≤ L` is layer `k - 1`). -/
@[expose] def LayeredSymCircuit.layerWidth {n L : ℕ} (C : LayeredSymCircuit n L) (k : ℕ) : ℕ :=
  if h0 : k = 0 then n
  else if h : k ≤ L then C.numGates ⟨k - 1, by omega⟩
  else 1

theorem LayeredSymCircuit.layerWidth_zero {n L : ℕ} (C : LayeredSymCircuit n L) :
    C.layerWidth 0 = n := by
  simp [layerWidth]

theorem LayeredSymCircuit.layerWidth_of_pos_le {n L : ℕ} (C : LayeredSymCircuit n L) {k : ℕ}
    (hk0 : k ≠ 0) (hkL : k ≤ L) :
    C.layerWidth k = C.numGates ⟨k - 1, by omega⟩ := by
  simp [layerWidth, hk0, hkL]

theorem LayeredSymCircuit.layerWidth_succ_of_le {n L : ℕ} (C : LayeredSymCircuit n L) {k : ℕ}
    (hkL : k + 1 ≤ L) :
    C.layerWidth (k + 1) = C.numGates ⟨k, by omega⟩ := by
  simp [layerWidth, hkL]

/-- Width of level `k` equals `prevLayerWidth n C.numGates ⟨k, hk⟩` for every `k < L`. -/
theorem LayeredSymCircuit.layerWidth_eq_prev {n L : ℕ} (C : LayeredSymCircuit n L)
    {k : ℕ} (hk : k < L) :
    C.layerWidth k = prevLayerWidth n C.numGates ⟨k, hk⟩ := by
  unfold layerWidth prevLayerWidth
  by_cases h0 : k = 0
  · simp [h0]
  · have hle : k ≤ L := le_of_lt hk
    simp [h0, hle]

/-- Evaluate all gates at level `k` (`0 ≤ k ≤ L`) of circuit `C` on binary input `x`. -/
@[expose] def LayeredSymCircuit.evalLayer {n L : ℕ} (C : LayeredSymCircuit n L) (x : Fin n → Bool) :
    (k : ℕ) → Fin (C.layerWidth k) → Bool
  | 0 => fun j ↦ x (Fin.cast (by simp [layerWidth]) j)
  | k + 1 => fun g ↦
    if hk : k < L then
      let g' : Fin (C.numGates ⟨k, hk⟩) :=
        Fin.cast (by simp [layerWidth, Nat.succ_le_of_lt hk]) g
      let wt : ℕ := ∑ e : Fin (C.fanIn ⟨k, hk⟩ g'),
        if C.evalLayer x k
            (Fin.cast (C.layerWidth_eq_prev hk).symm (C.wires ⟨k, hk⟩ g' e))
        then 1 else 0
      C.sym ⟨k, hk⟩ g' wt
    else false

theorem LayeredSymCircuit.evalLayer_zero {n L : ℕ} (C : LayeredSymCircuit n L) (x : Fin n → Bool)
    (j : Fin (C.layerWidth 0)) :
    C.evalLayer x 0 j = x (Fin.cast C.layerWidth_zero j) := by
  simp [evalLayer]

theorem LayeredSymCircuit.evalLayer_succ_of_lt {n L : ℕ} (C : LayeredSymCircuit n L)
    (x : Fin n → Bool) {k : ℕ} (hk : k < L) (g : Fin (C.layerWidth (k + 1))) :
    C.evalLayer x (k + 1) g =
      let g' : Fin (C.numGates ⟨k, hk⟩) :=
        Fin.cast (C.layerWidth_succ_of_le (Nat.succ_le_of_lt hk)) g
      C.sym ⟨k, hk⟩ g' (∑ e : Fin (C.fanIn ⟨k, hk⟩ g'),
        if C.evalLayer x k (Fin.cast (C.layerWidth_eq_prev hk).symm (C.wires ⟨k, hk⟩ g' e))
        then 1 else 0) := by
  simp [evalLayer, hk]

/-- Output Boolean value of a depth-`L` (`L > 0`) layered symmetric circuit `C` on input `x`,
read from gate `0` of layer `L - 1`. -/
@[expose] def LayeredSymCircuit.eval {n L : ℕ} (C : LayeredSymCircuit n L) (hL : 0 < L)
    (x : Fin n → Bool) : Bool :=
  C.evalLayer x L ⟨0, by
    unfold layerWidth
    have h0 : L ≠ 0 := by omega
    simp only [h0, ↓reduceDIte, le_rfl]
    exact C.hnumGates ⟨L - 1, by omega⟩⟩

/-- Total wire count `s` of circuit `C` across all `L` layers. -/
@[expose] def LayeredSymCircuit.wireCount {n L : ℕ} (C : LayeredSymCircuit n L) : ℕ :=
  ∑ ℓ : Fin L, ∑ g : Fin (C.numGates ℓ), C.fanIn ℓ g

/-- Total wires in a single layer `ℓ` are bounded by `C.wireCount`. -/
theorem LayeredSymCircuit.layerWires_le_wireCount {n L : ℕ} (C : LayeredSymCircuit n L)
    (ℓ : Fin L) :
    (∑ g : Fin (C.numGates ℓ), C.fanIn ℓ g) ≤ C.wireCount := by
  unfold wireCount
  exact Finset.single_le_sum (f := fun ℓ' ↦ ∑ g : Fin (C.numGates ℓ'), C.fanIn ℓ' g)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ)

/-- A position-dependent encoder-only Transformer `T` solves a layered symmetric circuit `C` on
input length `n` via position-wise input-bit embeddings `emb` (where token `i` depends solely on
bit `x i`) and a Boolean readout from position `0`. -/
@[expose] def NonUniformEncoderSolvesCircuit {n L L_T H d p f : ℕ} (C : LayeredSymCircuit n L)
    (hL : 0 < L) (T : NonUniformTransformer n L_T H d p f)
    (emb : Fin n → Bool → Fin (H * d) → ℝ)
    (readout : (Fin (H * d) → ℝ) → Bool) (hn : 0 < n) : Prop :=
  ∀ x : Fin n → Bool, readout (T.evalEncoder (fun i ↦ emb i (x i)) ⟨0, hn⟩) = C.eval hL x

/-! ## Greedy Bin Packing & Large-Gate Spreading (Appendix B) -/

/-- Total weight of a bin `b : List α` under weight function `w : α → ℕ`. -/
private def binWeight {α : Type*} (w : α → ℕ) (b : List α) : ℕ :=
  (b.map w).sum

/-- First-fit greedy insertion of item `a` into a list of bins of capacity `H`. -/
private def insertBin {α : Type*} (w : α → ℕ) (H : ℕ) (a : α) :
    List (List α) → List (List α)
  | [] => [[a]]
  | b :: bs =>
    if binWeight w b + w a ≤ H then (a :: b) :: bs
    else b :: insertBin w H a bs

/-- First-fit greedy bin packing of a list of items of weights `≤ H`. -/
private def greedyPack {α : Type*} (w : α → ℕ) (H : ℕ) : List α → List (List α)
  | [] => []
  | a :: as => insertBin w H a (greedyPack w H as)

private theorem insertBin_flatten_perm {α : Type*} (w : α → ℕ) (H : ℕ) (a : α) :
    ∀ bs : List (List α), (insertBin w H a bs).flatten.Perm (a :: bs.flatten)
  | [] => by simp [insertBin]
  | b :: bs => by
    unfold insertBin
    split_ifs
    · simp
    · simp only [List.flatten_cons]
      have ih := insertBin_flatten_perm w H a bs
      exact (ih.append_left b).trans List.perm_middle

private theorem greedyPack_flatten_perm {α : Type*} (w : α → ℕ) (H : ℕ) :
    ∀ items : List α, (greedyPack w H items).flatten.Perm items
  | [] => by simp [greedyPack]
  | a :: as =>
    (insertBin_flatten_perm w H a (greedyPack w H as)).trans
      ((greedyPack_flatten_perm w H as).cons a)

private theorem sum_binWeight_eq_flatten {α : Type*} (w : α → ℕ) :
    ∀ bs : List (List α), (bs.map (binWeight w)).sum = (bs.flatten.map w).sum
  | [] => rfl
  | b :: bs => by
    simp [binWeight, List.flatten_cons, List.map_append, List.sum_append,
      sum_binWeight_eq_flatten w bs]

private theorem insertBin_invariant {α : Type*} (w : α → ℕ) (H : ℕ) (a : α) (ha : w a ≤ H) :
    ∀ bs : List (List α),
      (∀ b ∈ bs, binWeight w b ≤ H) →
      bs.Pairwise (fun b₁ b₂ ↦ H < binWeight w b₁ + binWeight w b₂) →
      (∀ b ∈ insertBin w H a bs, binWeight w b ≤ H) ∧
      (insertBin w H a bs).Pairwise (fun b₁ b₂ ↦ H < binWeight w b₁ + binWeight w b₂)
  | [], _, _ => by
    refine ⟨fun b hb ↦ ?_, by simp [insertBin]⟩
    simp only [insertBin, List.mem_singleton] at hb
    subst hb; simpa [binWeight] using ha
  | b :: bs, hle, hpw => by
    unfold insertBin
    have hb_le : binWeight w b ≤ H := hle b (List.mem_cons_self ..)
    have hbs_le : ∀ b' ∈ bs, binWeight w b' ≤ H :=
      fun b' hb' ↦ hle b' (List.mem_cons_of_mem b hb')
    rw [List.pairwise_cons] at hpw
    split_ifs with hfit
    · refine ⟨fun b' hb' ↦ ?_, List.pairwise_cons.mpr ⟨fun b' hb' ↦ ?_, hpw.2⟩⟩
      · rcases List.mem_cons.mp hb' with rfl | hb'
        · have hbw : binWeight w (a :: b) = w a + binWeight w b := by simp [binWeight]
          omega
        · exact hbs_le b' hb'
      · have h1 := hpw.1 b' hb'
        have hbw : binWeight w (a :: b) = w a + binWeight w b := by simp [binWeight]
        omega
    · have ih := insertBin_invariant w H a ha bs hbs_le hpw.2
      have hmem_ge : ∀ b' ∈ insertBin w H a bs,
          H < binWeight w b + binWeight w b' := by
        have hpw1 := hpw.1
        clear ih hbs_le hpw hle
        induction bs with
        | nil =>
          intro b' hb'
          simp only [insertBin, List.mem_singleton] at hb'
          subst hb'
          have hbw : binWeight w [a] = w a := by simp [binWeight]
          omega
        | cons b₂ bs₂ ih₂ =>
          intro b' hb'
          unfold insertBin at hb'
          split_ifs at hb' with hfit₂
          · rcases List.mem_cons.mp hb' with rfl | hb'
            · have h1 := hpw1 b₂ (List.mem_cons_self ..)
              have hbw : binWeight w (a :: b₂) = w a + binWeight w b₂ := by simp [binWeight]
              omega
            · exact hpw1 b' (List.mem_cons_of_mem b₂ hb')
          · rcases List.mem_cons.mp hb' with rfl | hb'
            · exact hpw1 b' (List.mem_cons_self ..)
            · exact ih₂ (fun x hx ↦ hpw1 x (List.mem_cons_of_mem b₂ hx)) b' hb'
      refine ⟨fun b' hb' ↦ ?_, List.pairwise_cons.mpr ⟨hmem_ge, ih.2⟩⟩
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact hb_le
      · exact ih.1 b' hb'

private theorem greedyPack_invariant {α : Type*} (w : α → ℕ) (H : ℕ) :
    ∀ items : List α, (∀ a ∈ items, w a ≤ H) →
      (∀ b ∈ greedyPack w H items, binWeight w b ≤ H) ∧
      (greedyPack w H items).Pairwise (fun b₁ b₂ ↦ H < binWeight w b₁ + binWeight w b₂)
  | [], _ => ⟨by simp [greedyPack], by simp [greedyPack]⟩
  | a :: as, hle => by
    have ih := greedyPack_invariant w H as fun x hx ↦ hle x (List.mem_cons_of_mem a hx)
    exact insertBin_invariant w H a (hle a (List.mem_cons_self ..)) _ ih.1 ih.2

private theorem pairwise_heavy_length_bound {α : Type*} (w : α → ℕ) (H : ℕ)
    (bs : List (List α))
    (hpw : bs.Pairwise (fun b₁ b₂ ↦ H < binWeight w b₁ + binWeight w b₂))
    (h2 : 2 ≤ bs.length) :
    bs.length * (H + 1) ≤ 2 * (bs.map (binWeight w)).sum := by
  let k := bs.length
  let W : Fin k → ℕ := fun i ↦ binWeight w (bs[i.val])
  have hsum_eq : ∑ i : Fin k, W i = (bs.map (binWeight w)).sum := by
    rw [← List.sum_ofFn (f := W)]
    congr 1
    apply List.ext_getElem (by simp [k])
    intro i hi₁ hi₂
    simp [W]
  let shift : Fin k ≃ Fin k :=
    { toFun := fun i ↦ ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
      invFun := fun i ↦ ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ by
        apply Fin.ext; dsimp only
        rw [Nat.mod_add_mod, show i.val + 1 + (k - 1) = i.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i ↦ by
        apply Fin.ext; dsimp only
        rw [Nat.mod_add_mod, show i.val + (k - 1) + 1 = i.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
  have hpair : ∀ i : Fin k, H + 1 ≤ W i + W (shift i) := by
    intro i
    have hne : i.val ≠ (shift i).val := by
      change i.val ≠ (i.val + 1) % k
      by_cases hlast : i.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlast]; omega
      · have : i.val + 1 = k := by omega
        rw [this, Nat.mod_self]; omega
    rw [List.pairwise_iff_getElem] at hpw
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := hpw i.val (shift i).val i.isLt (shift i).isLt hlt
      dsimp only [W]; omega
    · have := hpw (shift i).val i.val (shift i).isLt i.isLt hgt
      dsimp only [W]; omega
  have hsum_pair : ∑ i : Fin k, (H + 1) ≤ ∑ i : Fin k, (W i + W (shift i)) :=
    Finset.sum_le_sum fun i _ ↦ hpair i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_add_distrib, Equiv.sum_comp shift W, ← two_mul, hsum_eq] at hsum_pair
  exact hsum_pair

/-- Number of positions needed to pack all small gates (`fanIn ≤ H`) and spread all large gates
(`fanIn > H`) in a layer with total wires `≤ s` is at most `n` whenever `n ≥ 2` and
`H = 5 * s / n + 1`. -/
private theorem layer_positions_le {m n s : ℕ} (hn : 2 ≤ n) (w : Fin m → ℕ)
    (hs : (∑ g : Fin m, w g) ≤ s) :
    let H := 5 * s / n + 1
    let smallList : List (Fin m) := (List.finRange m).filter fun g ↦ decide (w g ≤ H)
    let largeFinset : Finset (Fin m) := Finset.univ.filter fun g ↦ H < w g
    (greedyPack w H smallList).length +
      (∑ g ∈ largeFinset, (w g + H - 1) / H) ≤ n := by
  dsimp only
  set H := 5 * s / n + 1 with hH_def
  have hH_pos : 1 ≤ H := by rw [hH_def]; exact Nat.succ_pos _
  let smallList : List (Fin m) := (List.finRange m).filter fun g ↦ decide (w g ≤ H)
  let smallFinset : Finset (Fin m) := Finset.univ.filter fun g ↦ w g ≤ H
  let largeFinset : Finset (Fin m) := Finset.univ.filter fun g ↦ H < w g
  let bs := greedyPack w H smallList
  change bs.length + ∑ g ∈ largeFinset, (w g + H - 1) / H ≤ n
  have hinv := greedyPack_invariant w H smallList (by
    intro g hg; simpa [smallList] using (List.mem_filter.mp hg).2)
  have hsmall_nodup : smallList.Nodup :=
    (List.nodup_finRange m).filter _
  have hsmall_sum : (bs.map (binWeight w)).sum = ∑ g ∈ smallFinset, w g := by
    rw [sum_binWeight_eq_flatten, ((greedyPack_flatten_perm w H smallList).map w).sum_eq]
    have htoFinset : smallList.toFinset = smallFinset := by
      ext g; simp [smallList, smallFinset]
    rw [← htoFinset, List.sum_toFinset _ hsmall_nodup]
  have hsplit_sum : (∑ g ∈ smallFinset, w g) + (∑ g ∈ largeFinset, w g) = ∑ g : Fin m, w g := by
    rw [← Finset.sum_union]
    · congr 1; ext g; simp only [smallFinset, largeFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]; omega
    · rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
  have hlarge_mul : (∑ g ∈ largeFinset, (w g + H - 1) / H) * H ≤ 2 * ∑ g ∈ largeFinset, w g := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg ↦ ?_
    have hgt : H < w g := (Finset.mem_filter.mp hg).2
    have hdiv : (w g + H - 1) / H * H ≤ w g + H - 1 := Nat.div_mul_le_self _ H
    omega
  have h5s : 5 * s < H * n := by
    have h1 : 5 * s = n * (5 * s / n) + 5 * s % n := (Nat.div_add_mod (5 * s) n).symm
    have h2 : 5 * s % n < n := Nat.mod_lt _ (by omega)
    have h3 : H * n = n * (5 * s / n) + n := by rw [hH_def]; ring
    omega
  by_cases hbs2 : 2 ≤ bs.length
  · have hsmall_mul : bs.length * H ≤ 2 * ∑ g ∈ smallFinset, w g := by
      have h1 := pairwise_heavy_length_bound w H bs hinv.2 hbs2
      rw [hsmall_sum] at h1
      have h2 : bs.length * H ≤ bs.length * (H + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have htot_mul : (bs.length + ∑ g ∈ largeFinset, (w g + H - 1) / H) * H ≤ 2 * s := by
      rw [add_mul]
      omega
    have hlt : (bs.length + ∑ g ∈ largeFinset, (w g + H - 1) / H) * H < n * H := by
      have : 2 * s < n * H := by rw [mul_comm n H]; omega
      omega
    exact le_of_lt (Nat.lt_of_mul_lt_mul_right hlt)
  · have htot_mul : (∑ g ∈ largeFinset, (w g + H - 1) / H) * H ≤ 2 * s := by omega
    have h5q : 5 * ((∑ g ∈ largeFinset, (w g + H - 1) / H) * H) ≤ 10 * s := by omega
    have hlt : 5 * (∑ g ∈ largeFinset, (w g + H - 1) / H) < 2 * n := by
      have : 5 * (∑ g ∈ largeFinset, (w g + H - 1) / H) * H < (2 * n) * H := by
        calc 5 * (∑ g ∈ largeFinset, (w g + H - 1) / H) * H
            = 5 * ((∑ g ∈ largeFinset, (w g + H - 1) / H) * H) := by ring
          _ ≤ 10 * s := h5q
          _ = 2 * (5 * s) := by ring
          _ < 2 * (H * n) := Nat.mul_lt_mul_of_pos_left h5s (by norm_num)
          _ = (2 * n) * H := by ring
      exact Nat.lt_of_mul_lt_mul_right this
    omega

/-! ## Piecewise-Linear 2-Layer Indicator Identity & Non-Uniform Retrieval Head -/

/-- Exact 2-layer piecewise-linear (ReLU) indicator for natural numbers:
`max(S - (t - 1), 0) - 2 * max(S - t, 0) + max(S - (t + 1), 0) = 1[S = t]`. -/
theorem piecewiseIndicator_eq (S t : ℕ) :
    max ((S : ℝ) - ((t : ℝ) - 1)) 0 - 2 * max ((S : ℝ) - (t : ℝ)) 0 +
      max ((S : ℝ) - ((t : ℝ) + 1)) 0 = if S = t then 1 else 0 := by
  by_cases hlt : S < t
  · have hle : (S : ℝ) ≤ (t : ℝ) - 1 := by
      have : S + 1 ≤ t := hlt
      have : (S : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast this
      linarith
    have hne : S ≠ t := by omega
    simp only [hne, ↓reduceIte]
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · by_cases heq : S = t
    · subst heq
      simp only [↓reduceIte]
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · have hgt : t + 1 ≤ S := by omega
      have hge : (t : ℝ) + 1 ≤ (S : ℝ) := by exact_mod_cast hgt
      simp only [heq, ↓reduceIte]
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring

/-- Binary bit-vector of length `B` representing a natural number `k`. -/
def natBits (B k : ℕ) : Fin B → Bool :=
  fun b ↦ k.testBit b.val

/-- Two natural numbers strictly below `2 ^ B` have identical `B`-bit representations iff equal. -/
theorem natBits_eq_iff {B k₁ k₂ : ℕ} (h₁ : k₁ < 2 ^ B) (h₂ : k₂ < 2 ^ B) :
    natBits B k₁ = natBits B k₂ ↔ k₁ = k₂ := by
  constructor
  · intro heq
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < B
    · exact congrFun heq ⟨i, hi⟩
    · have hlt₁ : k₁ < 2 ^ i := lt_of_lt_of_le h₁ (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hlt₂ : k₂ < 2 ^ i := lt_of_lt_of_le h₂ (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_eq_false_of_lt hlt₁, Nat.testBit_eq_false_of_lt hlt₂]
  · rintro rfl; rfl

/-- Position-dependent binary-key retrieval/averaging attention head of head dimension `d`
(`2 * B + 1 ≤ d`, `1 ≤ H`). Using only bias coordinate `0` of `x` (assumed `= 1`), position `r`
queries key `qKey r : Fin B → Bool`, position `t` advertises key `aKey t : Fin B → Bool`, and
position `t`'s value matrix maps coordinate `c : Fin d` to `x t j` when `valSrc t c = some j`
(and `0` otherwise). -/
def mkConstKeyHead {n H d B : ℕ} (τ : ℝ)
    (qKey aKey : Fin n → Fin B → Bool)
    (valSrc : Fin n → Fin d → Option (Fin (H * d))) : NonUniformAttentionHead n H d where
  Q r := Matrix.of fun i j ↦
    if j.val = 0 then
      if h1 : i.val < B then if qKey r ⟨i.val, h1⟩ then τ else 0
      else if h2 : i.val < 2 * B then if qKey r ⟨i.val - B, by omega⟩ then 0 else τ
      else if i.val = 2 * B then -τ * (B : ℝ)
      else 0
    else 0
  K t := Matrix.of fun i j ↦
    if j.val = 0 then
      if h1 : i.val < B then if aKey t ⟨i.val, h1⟩ then 1 else 0
      else if h2 : i.val < 2 * B then if aKey t ⟨i.val - B, by omega⟩ then 0 else 1
      else if i.val = 2 * B then 1
      else 0
    else 0
  V t := Matrix.of fun c j ↦
    match valSrc t c with
    | some j₀ => if j = j₀ then 1 else 0
    | none => 0

/-- Coordinate evaluation of the value projection of `mkConstKeyHead`. -/
theorem mulVec_V_mkConstKeyHead {n H d B : ℕ} (τ : ℝ)
    (qKey aKey : Fin n → Fin B → Bool) (valSrc : Fin n → Fin d → Option (Fin (H * d)))
    (t : Fin n) (v : Fin (H * d) → ℝ) (c : Fin d) :
    ((mkConstKeyHead τ qKey aKey valSrc).V t).mulVec v c =
      match valSrc t c with
      | some j₀ => v j₀
      | none => 0 := by
  change ∑ j : Fin (H * d), (mkConstKeyHead τ qKey aKey valSrc).V t c j * v j = _
  dsimp only [mkConstKeyHead, Matrix.of_apply]
  cases h : valSrc t c with
  | none => simp
  | some j₀ =>
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact pre-softmax attention score of `mkConstKeyHead` when bias coordinate `0` equals `1`. -/
theorem attnScore_mkConstKeyHead {n H d B : ℕ} (hH : 1 ≤ H) (hd : 2 * B + 1 ≤ d) (τ : ℝ)
    (qKey aKey : Fin n → Fin B → Bool) (valSrc : Fin n → Fin d → Option (Fin (H * d)))
    (x : Fin n → Fin (H * d) → ℝ) (r t : Fin n)
    (hr0 : x r ⟨0, Nat.mul_pos hH (by omega)⟩ = 1)
    (ht0 : x t ⟨0, Nat.mul_pos hH (by omega)⟩ = 1) :
    attnScore (mkConstKeyHead τ qKey aKey valSrc) x r t =
      (∑ k : Fin B, ((if qKey r k then τ else 0) * (if aKey t k then 1 else 0) +
        (if qKey r k then 0 else τ) * (if aKey t k then 0 else 1))) - τ * (B : ℝ) := by
  have hHd : 0 < H * d := Nat.mul_pos hH (by omega)
  have hsum0 : ∀ (val : ℝ) (v : Fin (H * d) → ℝ),
      (∑ j : Fin (H * d), (if j.val = 0 then val else 0) * v j) = val * v ⟨0, hHd⟩ := by
    intro val v
    rw [Finset.sum_eq_single ⟨0, hHd⟩]
    · simp
    · intro j _ hne
      have : j.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [attnScore_eq]
  have hQ : ∀ i : Fin d, ((mkConstKeyHead τ qKey aKey valSrc).Q r).mulVec (x r) i =
      if h1 : i.val < B then if qKey r ⟨i.val, h1⟩ then τ else 0
      else if h2 : i.val < 2 * B then if qKey r ⟨i.val - B, by omega⟩ then 0 else τ
      else if i.val = 2 * B then -τ * (B : ℝ) else 0 := by
    intro i
    change ∑ j : Fin (H * d), _ * x r j = _
    dsimp only [mkConstKeyHead, Matrix.of_apply]
    rw [hsum0, hr0, mul_one]
  have hK : ∀ i : Fin d, ((mkConstKeyHead τ qKey aKey valSrc).K t).mulVec (x t) i =
      if h1 : i.val < B then if aKey t ⟨i.val, h1⟩ then 1 else 0
      else if h2 : i.val < 2 * B then if aKey t ⟨i.val - B, by omega⟩ then 0 else 1
      else if i.val = 2 * B then 1 else 0 := by
    intro i
    change ∑ j : Fin (H * d), _ * x t j = _
    dsimp only [mkConstKeyHead, Matrix.of_apply]
    rw [hsum0, ht0, mul_one]
  simp_rw [hQ, hK]
  let s1 : Finset (Fin d) := Finset.univ.filter fun i ↦ i.val < B
  let s2 : Finset (Fin d) := Finset.univ.filter fun i ↦ B ≤ i.val ∧ i.val < 2 * B
  let s3 : Finset (Fin d) := {⟨2 * B, by omega⟩}
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin d)), i ∉ s1 ∪ s2 ∪ s3 →
      (if h1 : i.val < B then if qKey r ⟨i.val, h1⟩ then τ else 0
        else if h2 : i.val < 2 * B then if qKey r ⟨i.val - B, by omega⟩ then 0 else τ
        else if i.val = 2 * B then -τ * (B : ℝ) else 0) *
      (if h1 : i.val < B then if aKey t ⟨i.val, h1⟩ then 1 else 0
        else if h2 : i.val < 2 * B then if aKey t ⟨i.val - B, by omega⟩ then 0 else 1
        else if i.val = 2 * B then 1 else 0) = 0 := by
    intro i _ hnot
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff] at hnot
    have h1 : ¬ i.val < B := by omega
    have h2 : ¬ i.val < 2 * B := by omega
    have h3 : i.val ≠ 2 * B := by omega
    simp [h1, h2, h3]
  rw [← Finset.sum_subset (Finset.subset_univ (s1 ∪ s2 ∪ s3)) hzero]
  have hd12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hd123 : Disjoint (s1 ∪ s2) s3 := by
    rw [Finset.disjoint_left]; intro i h12 h3
    simp only [s1, s2, s3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff] at h12 h3; omega
  rw [Finset.sum_union hd123, Finset.sum_union hd12]
  have hsum1 : ∑ i ∈ s1,
      (if h1 : i.val < B then if qKey r ⟨i.val, h1⟩ then τ else 0
        else if h2 : i.val < 2 * B then if qKey r ⟨i.val - B, by omega⟩ then 0 else τ
        else if i.val = 2 * B then -τ * (B : ℝ) else 0) *
      (if h1 : i.val < B then if aKey t ⟨i.val, h1⟩ then 1 else 0
        else if h2 : i.val < 2 * B then if aKey t ⟨i.val - B, by omega⟩ then 0 else 1
        else if i.val = 2 * B then 1 else 0) =
      ∑ k : Fin B, (if qKey r k then τ else 0) * (if aKey t k then 1 else 0) := by
    refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
      (fun i hi ↦ ?_)
    have h1 : i.val < B := (Finset.mem_filter.mp hi).2
    simp only [h1, ↓reduceDIte]
  have hsum2 : ∑ i ∈ s2,
      (if h1 : i.val < B then if qKey r ⟨i.val, h1⟩ then τ else 0
        else if h2 : i.val < 2 * B then if qKey r ⟨i.val - B, by omega⟩ then 0 else τ
        else if i.val = 2 * B then -τ * (B : ℝ) else 0) *
      (if h1 : i.val < B then if aKey t ⟨i.val, h1⟩ then 1 else 0
        else if h2 : i.val < 2 * B then if aKey t ⟨i.val - B, by omega⟩ then 0 else 1
        else if i.val = 2 * B then 1 else 0) =
      ∑ k : Fin B, (if qKey r k then 0 else τ) * (if aKey t k then 0 else 1) := by
    refine Finset.sum_bij
      (fun i hi ↦ ⟨i.val - B, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
      (fun k _ ↦ ⟨⟨B + k.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩)
      (fun i hi ↦ ?_)
    have h12 := (Finset.mem_filter.mp hi).2
    have h1 : ¬ i.val < B := by omega
    have h2 : i.val < 2 * B := h12.2
    simp only [h1, h2, ↓reduceDIte]
  have hsum3 : ∑ i ∈ s3,
      (if h1 : i.val < B then if qKey r ⟨i.val, h1⟩ then τ else 0
        else if h2 : i.val < 2 * B then if qKey r ⟨i.val - B, by omega⟩ then 0 else τ
        else if i.val = 2 * B then -τ * (B : ℝ) else 0) *
      (if h1 : i.val < B then if aKey t ⟨i.val, h1⟩ then 1 else 0
        else if h2 : i.val < 2 * B then if aKey t ⟨i.val - B, by omega⟩ then 0 else 1
        else if i.val = 2 * B then 1 else 0) = -τ * (B : ℝ) := by
    have h1 : ¬ 2 * B < B := by omega
    simp [s3, h1]
  rw [hsum1, hsum2, hsum3, ← Finset.sum_add_distrib]
  ring

/-! ## Layer Layout Schedule Structure -/

/-- Explicit token-position and wire-slot layout for a single circuit layer of `m` gates on `n`
token positions with `H` attention heads per position (`H ≥ 1`). -/
structure LayerSchedule (n H m : ℕ) (w : Fin m → ℕ) where
  /-- Number of chunks assigned to each gate (`1` for small gates `w g ≤ H`,
  `⌈w g / H⌉` for large gates `w g > H`). -/
  numChunks : Fin m → ℕ
  /-- Positivity of `numChunks g`. -/
  hnumChunks_pos : ∀ g, 0 < numChunks g
  /-- Small gates have `1` chunk; large gates have `numChunks g * H ≥ w g`. -/
  hsmall_one : ∀ g, w g ≤ H → numChunks g = 1
  /-- Chunk position in `Fin n` for gate `g` and chunk `c : Fin (numChunks g)`. -/
  chunkPos : (g : Fin m) → Fin (numChunks g) → Fin n
  /-- For small gates (`w g ≤ H`), starting wire slot inside `Fin H`. -/
  smallStart : Fin m → ℕ
  /-- Small-gate wire slots fit inside `Fin H`. -/
  hsmall_fit : ∀ g, w g ≤ H → smallStart g + w g ≤ H
  /-- Wire assignment `(pos, headSlot)` for each wire `(g, e)` of gate `g`. -/
  wirePos : (g : Fin m) → Fin (w g) → Fin n
  /-- Head slot `Fin H` assigned to wire `(g, e)` at `wirePos g e`. -/
  wireSlot : (g : Fin m) → Fin (w g) → Fin H
  /-- Consistency of `wirePos` with chunks: small gate wires live at `chunkPos g 0`,
  large gate wire `e` lives at `chunkPos g ⟨e / H, _⟩`. -/
  hwirePos_small : ∀ g, w g ≤ H → ∀ e : Fin (w g),
    wirePos g e = chunkPos g ⟨0, hnumChunks_pos g⟩ ∧
    (wireSlot g e).val = smallStart g + e.val
  /-- Large-gate chunk membership: every wire `e` of large gate `g` belongs to chunk `e / H`. -/
  hwirePos_large : ∀ g, H < w g → ∀ e : Fin (w g),
    ∃ hc : e.val / H < numChunks g,
      wirePos g e = chunkPos g ⟨e.val / H, hc⟩ ∧ (wireSlot g e).val = e.val % H
  /-- Distinct wires assigned to the same position have distinct head slots! -/
  hwire_inj : ∀ g₁ e₁ g₂ e₂,
    wirePos g₁ e₁ = wirePos g₂ e₂ → wireSlot g₁ e₁ = wireSlot g₂ e₂ →
    g₁ = g₂ ∧ e₁.val = e₂.val
  /-- Large-gate chunk positions are pairwise distinct across all large gates and chunks, and
  disjoint from all small-gate positions! -/
  hlarge_disj_small : ∀ g₁, H < w g₁ → ∀ (c : Fin (numChunks g₁)) g₂, w g₂ ≤ H →
    chunkPos g₁ c ≠ chunkPos g₂ ⟨0, hnumChunks_pos g₂⟩
  /-- Large-gate chunk positions are injective in `(g, c)`. -/
  hlarge_inj : ∀ g₁, H < w g₁ → ∀ (c₁ : Fin (numChunks g₁)) g₂, H < w g₂ →
    ∀ c₂ : Fin (numChunks g₂),
    chunkPos g₁ c₁ = chunkPos g₂ c₂ → g₁ = g₂ ∧ c₁.val = c₂.val
  /-- Output slot of gate `g` at its lead position `chunkPos g ⟨0, _⟩`:
  `smallStart g` for small gates, `0` for large gates. -/
  outSlot : Fin m → Fin H
  /-- Every large gate (`H < w g`) uses output slot `0`. -/
  hout_large : ∀ g, H < w g → (outSlot g).val = 0
  /-- Output slots of distinct gates sharing the same lead position are distinct! -/
  hout_inj : ∀ g₁ g₂,
    chunkPos g₁ ⟨0, hnumChunks_pos g₁⟩ = chunkPos g₂ ⟨0, hnumChunks_pos g₂⟩ →
    outSlot g₁ = outSlot g₂ → g₁ = g₂

/-- Construct a `LayerSchedule` for any layer of `m` gates with `1 ≤ w g` and total wires `≤ s`
using greedy bin packing for small gates and spreading for large gates (`n ≥ 2`, `H = 5s/n + 1`). -/
noncomputable def buildLayerSchedule {n m s : ℕ} (hn : 2 ≤ n) (w : Fin m → ℕ)
    (hw1 : ∀ g, 1 ≤ w g) (hs : (∑ g : Fin m, w g) ≤ s) :
    LayerSchedule n (5 * s / n + 1) m w := by
  classical
  let H := 5 * s / n + 1
  change LayerSchedule n H m w
  have hH_pos : 1 ≤ H := Nat.succ_pos _
  let smallList : List (Fin m) := (List.finRange m).filter fun g ↦ decide (w g ≤ H)
  let largeFinset : Finset (Fin m) := Finset.univ.filter fun g ↦ H < w g
  let bs := greedyPack w H smallList
  have hinv := greedyPack_invariant w H smallList (by
    intro g hg; simpa [smallList] using (List.mem_filter.mp hg).2)
  have hperm := greedyPack_flatten_perm w H smallList
  have hpos_le : bs.length + ∑ g ∈ largeFinset, (w g + H - 1) / H ≤ n :=
    layer_positions_le hn w hs
  let LargePair := (g : {g : Fin m // H < w g}) × Fin ((w g.1 + H - 1) / H)
  have hcard_lp : Fintype.card LargePair = ∑ g ∈ largeFinset, (w g + H - 1) / H := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    refine Finset.sum_bij (fun g _ ↦ g.1) ?_ ?_ ?_ ?_
    · intro g _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩
    · intro g₁ _ g₂ _ h; exact Subtype.ext h
    · intro g hg; exact ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  let lpEquiv : LargePair ≃ Fin (∑ g ∈ largeFinset, (w g + H - 1) / H) :=
    (Fintype.equivFin LargePair).trans (finCongr hcard_lp)
  have hex_bin : ∀ g : Fin m, w g ≤ H →
      ∃ (bi : Fin bs.length), g ∈ bs[bi.val] := by
    intro g hg
    have hmem_flat : g ∈ bs.flatten := hperm.mem_iff.mpr (by simp [smallList, hg])
    rw [List.mem_flatten] at hmem_flat
    obtain ⟨b, hb_bs, hg_b⟩ := hmem_flat
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb_bs
    exact ⟨⟨idx, hidx⟩, hg_b⟩
  let smallBinIdx (g : Fin m) : ℕ :=
    if hg : w g ≤ H then (hex_bin g hg).choose.val else 0
  have hsmallBinIdx_lt : ∀ g (hg : w g ≤ H), smallBinIdx g < bs.length := by
    intro g hg; simp only [smallBinIdx, hg, ↓reduceDIte]; exact (hex_bin g hg).choose.isLt
  have hmem_smallBin : ∀ g (hg : w g ≤ H), g ∈ bs[smallBinIdx g]'(hsmallBinIdx_lt g hg) := by
    intro g hg; simp only [smallBinIdx, hg, ↓reduceDIte]; exact (hex_bin g hg).choose_spec
  let prefixWeight (b : List (Fin m)) (g : Fin m) : ℕ :=
    ((b.take (b.idxOf g)).map w).sum
  have hprefix_fit : ∀ (b : List (Fin m)), ∀ g ∈ b,
      prefixWeight b g + w g ≤ binWeight w b := by
    intro b g hg
    have hidx : b.idxOf g < b.length := List.idxOf_lt_length_iff.mpr hg
    have hget : b[b.idxOf g] = g := List.getElem_idxOf hidx
    have hsplit : b = b.take (b.idxOf g) ++ g :: b.drop (b.idxOf g + 1) := by
      have h1 := List.take_append_drop (b.idxOf g) b
      have h2 := List.cons_getElem_drop_succ (l := b) (n := b.idxOf g) (h := hidx)
      rw [hget] at h2
      rw [h2]; exact h1.symm
    have hsum : binWeight w b = prefixWeight b g + w g + ((b.drop (b.idxOf g + 1)).map w).sum := by
      conv_lhs => rw [hsplit]
      simp [binWeight, prefixWeight, List.map_append, List.sum_append, Nat.add_assoc]
    omega
  have hprefix_disj : ∀ (b : List (Fin m)), ∀ g₁ ∈ b, ∀ g₂ ∈ b, g₁ ≠ g₂ →
      prefixWeight b g₁ + w g₁ ≤ prefixWeight b g₂ ∨
      prefixWeight b g₂ + w g₂ ≤ prefixWeight b g₁ := by
    intro b g₁ hg₁ g₂ hg₂ hne
    have hi₁ : b.idxOf g₁ < b.length := List.idxOf_lt_length_iff.mpr hg₁
    have hi₂ : b.idxOf g₂ < b.length := List.idxOf_lt_length_iff.mpr hg₂
    have hidx_ne : b.idxOf g₁ ≠ b.idxOf g₂ := by
      intro heq
      have h1 : b[b.idxOf g₁] = g₁ := List.getElem_idxOf hi₁
      have h2 : b[b.idxOf g₂] = g₂ := List.getElem_idxOf hi₂
      exact hne (by rw [← h1, ← h2]; congr 1)
    have haux : ∀ a c, a ∈ b → c ∈ b → b.idxOf a < b.idxOf c →
        prefixWeight b a + w a ≤ prefixWeight b c := by
      intro a c ha hc hlt
      have hia : b.idxOf a < b.length := List.idxOf_lt_length_iff.mpr ha
      have hga : b[b.idxOf a] = a := List.getElem_idxOf hia
      have htake_eq : b.take (b.idxOf c) =
          b.take (b.idxOf a) ++ a :: (b.take (b.idxOf c)).drop (b.idxOf a + 1) := by
        have h1 := (List.take_append_drop (b.idxOf a) (b.take (b.idxOf c))).symm
        rw [List.take_take, Nat.min_eq_left (le_of_lt hlt)] at h1
        have hlen : b.idxOf a < (b.take (b.idxOf c)).length := by
          rw [List.length_take]; omega
        have h2 :=
          List.cons_getElem_drop_succ (l := b.take (b.idxOf c)) (n := b.idxOf a) (h := hlen)
        have hget' : (b.take (b.idxOf c))[b.idxOf a] = a := by
          rw [List.getElem_take]; exact hga
        rw [hget'] at h2
        rw [h2]; exact h1
      have hsum : prefixWeight b c =
          prefixWeight b a + w a + (((b.take (b.idxOf c)).drop (b.idxOf a + 1)).map w).sum := by
        unfold prefixWeight
        conv_lhs => rw [htake_eq]
        simp [List.map_append, List.sum_append, Nat.add_assoc]
      omega
    rcases Nat.lt_or_gt_of_ne hidx_ne with hlt | hgt
    · exact Or.inl (haux g₁ g₂ hg₁ hg₂ hlt)
    · exact Or.inr (haux g₂ g₁ hg₂ hg₁ hgt)
  let numC (g : Fin m) : ℕ := if w g ≤ H then 1 else (w g + H - 1) / H
  have hnumC_pos : ∀ g, 0 < numC g := by
    intro g; unfold numC; split_ifs with h
    · norm_num
    · have : H ≤ w g + H - 1 := by omega
      exact Nat.div_pos this (by omega)
  let cPos (g : Fin m) (c : Fin (numC g)) : Fin n :=
    if hg : w g ≤ H then
      ⟨smallBinIdx g, lt_of_lt_of_le (hsmallBinIdx_lt g hg) (by omega)⟩
    else
      let lp : LargePair := ⟨⟨g, by omega⟩, Fin.cast (by simp [numC, hg]) c⟩
      ⟨bs.length + (lpEquiv lp).val, by have := (lpEquiv lp).isLt; omega⟩
  let sStart (g : Fin m) : ℕ :=
    if hg : w g ≤ H then prefixWeight (bs[smallBinIdx g]'(hsmallBinIdx_lt g hg)) g else 0
  have hsStart_fit : ∀ g (hg : w g ≤ H), sStart g + w g ≤ H := by
    intro g hg
    simp only [sStart, hg, ↓reduceDIte]
    have h1 := hprefix_fit _ g (hmem_smallBin g hg)
    have h2 := hinv.1 _ (List.getElem_mem (hsmallBinIdx_lt g hg))
    omega
  refine
    { numChunks := numC
      hnumChunks_pos := hnumC_pos
      hsmall_one := fun g hg ↦ by simp [numC, hg]
      chunkPos := cPos
      smallStart := sStart
      hsmall_fit := hsStart_fit
      wirePos := fun g e ↦
        if hg : w g ≤ H then cPos g ⟨0, hnumC_pos g⟩
        else cPos g ⟨e.val / H, by
          simp only [numC, hg, ↓reduceIte]
          have h1 : e.val < w g := e.isLt
          have h2 : e.val / H * H ≤ e.val := Nat.div_mul_le_self _ H
          have h3 : (e.val / H + 1) * H ≤ w g + H - 1 := by
            have : e.val + H ≤ w g + H - 1 := by omega
            have : (e.val / H + 1) * H = e.val / H * H + H := by ring
            omega
          have := Nat.div_le_div_right (c := H) h3
          rw [Nat.mul_div_cancel _ (by omega)] at this
          omega⟩
      wireSlot := fun g e ↦
        if hg : w g ≤ H then ⟨sStart g + e.val, by have := hsStart_fit g hg; have := e.isLt; omega⟩
        else ⟨e.val % H, Nat.mod_lt _ (by omega)⟩
      hwirePos_small := fun g hg e ↦ by simp [hg]
      hwirePos_large := fun g hw e ↦ by
        have hnot : ¬ w g ≤ H := by omega
        refine ⟨?_, ?_, ?_⟩
        · simp only [numC, hnot, ↓reduceIte]
          have h1 : e.val < w g := e.isLt
          have h2 : e.val / H * H ≤ e.val := Nat.div_mul_le_self _ H
          have h3 : (e.val / H + 1) * H ≤ w g + H - 1 := by
            have : (e.val / H + 1) * H = e.val / H * H + H := by ring
            omega
          have := Nat.div_le_div_right (c := H) h3
          rw [Nat.mul_div_cancel _ (by omega)] at this
          omega
        · simp [hnot]
        · simp [hnot]
      hwire_inj := ?_
      hlarge_disj_small := ?_
      hlarge_inj := ?_
      outSlot := fun g ↦
        if hg : w g ≤ H then ⟨sStart g, by have := hsStart_fit g hg; have := hw1 g; omega⟩
        else ⟨0, by omega⟩
      hout_large := fun g hw ↦ by
        have hnot : ¬ w g ≤ H := by omega
        simp [hnot]
      hout_inj := ?_ }
  · intro g₁ e₁ g₂ e₂ hpos hslot
    by_cases hg₁ : w g₁ ≤ H <;> by_cases hg₂ : w g₂ ≤ H
    · simp only [hg₁, hg₂, ↓reduceDIte, cPos, Fin.ext_iff] at hpos hslot
      have hbi : smallBinIdx g₁ = smallBinIdx g₂ := hpos
      have hg₁_mem : g₁ ∈ bs[smallBinIdx g₁]'(hsmallBinIdx_lt g₁ hg₁) := hmem_smallBin g₁ hg₁
      have hg₂_mem : g₂ ∈ bs[smallBinIdx g₁]'(hsmallBinIdx_lt g₁ hg₁) := by
        have := hmem_smallBin g₂ hg₂; simp only [hbi]; exact this
      have hgeq : g₁ = g₂ := by
        by_contra hne
        have hdisj := hprefix_disj _ g₁ hg₁_mem g₂ hg₂_mem hne
        have hs1 : sStart g₁ = prefixWeight (bs[smallBinIdx g₁]'(hsmallBinIdx_lt g₁ hg₁)) g₁ := by
          simp [sStart, hg₁]
        have hs2 : sStart g₂ = prefixWeight (bs[smallBinIdx g₁]'(hsmallBinIdx_lt g₁ hg₁)) g₂ := by
          simp [sStart, hg₂, hbi]
        have he₁ := e₁.isLt; have he₂ := e₂.isLt
        omega
      subst hgeq; exact ⟨rfl, by omega⟩
    · simp only [hg₁, hg₂, ↓reduceDIte, cPos, Fin.ext_iff] at hpos
      have := hsmallBinIdx_lt g₁ hg₁; omega
    · simp only [hg₁, hg₂, ↓reduceDIte, cPos, Fin.ext_iff] at hpos
      have := hsmallBinIdx_lt g₂ hg₂; omega
    · simp only [hg₁, hg₂, ↓reduceDIte, cPos, Fin.ext_iff] at hpos hslot
      have hlp_val := Nat.add_left_cancel hpos
      have hlp_eq := lpEquiv.injective (Fin.ext hlp_val)
      have hgeq : g₁ = g₂ := congrArg (fun p : LargePair ↦ p.1.1) hlp_eq
      subst hgeq
      have hc_eq : e₁.val / H = e₂.val / H := by
        have h2 := eq_of_heq (Sigma.mk.inj hlp_eq).2
        simpa using congrArg Fin.val h2
      have hmod_eq : e₁.val % H = e₂.val % H := hslot
      have h1 := Nat.div_add_mod e₁.val H
      have h2 := Nat.div_add_mod e₂.val H
      rw [hc_eq, hmod_eq] at h1
      exact ⟨rfl, h1.symm.trans h2⟩
  · intro g₁ hw₁ c g₂ hw₂ hpos
    have hnot : ¬ w g₁ ≤ H := by omega
    simp only [cPos, hnot, hw₂, ↓reduceDIte, Fin.ext_iff] at hpos
    have := hsmallBinIdx_lt g₂ hw₂; omega
  · intro g₁ hw₁ c₁ g₂ hw₂ c₂ hpos
    have hnot₁ : ¬ w g₁ ≤ H := by omega
    have hnot₂ : ¬ w g₂ ≤ H := by omega
    simp only [cPos, hnot₁, hnot₂, ↓reduceDIte, Fin.ext_iff] at hpos
    have hlp_val := Nat.add_left_cancel hpos
    have hlp_eq := lpEquiv.injective (Fin.ext hlp_val)
    have hgeq : g₁ = g₂ := congrArg (fun p : LargePair ↦ p.1.1) hlp_eq
    subst hgeq
    have h2 := eq_of_heq (Sigma.mk.inj hlp_eq).2
    exact ⟨rfl, by simpa using congrArg Fin.val h2⟩
  · intro g₁ g₂ hpos hslot
    by_cases hg₁ : w g₁ ≤ H <;> by_cases hg₂ : w g₂ ≤ H
    · simp only [cPos, hg₁, hg₂, ↓reduceDIte, Fin.ext_iff] at hpos hslot
      have hbi : smallBinIdx g₁ = smallBinIdx g₂ := hpos
      have hg₁_mem : g₁ ∈ bs[smallBinIdx g₁]'(hsmallBinIdx_lt g₁ hg₁) := hmem_smallBin g₁ hg₁
      have hg₂_mem : g₂ ∈ bs[smallBinIdx g₁]'(hsmallBinIdx_lt g₁ hg₁) := by
        have := hmem_smallBin g₂ hg₂; simp only [hbi]; exact this
      by_contra hne
      have hdisj := hprefix_disj _ g₁ hg₁_mem g₂ hg₂_mem hne
      have hs1 : sStart g₁ = prefixWeight (bs[smallBinIdx g₁]'(hsmallBinIdx_lt g₁ hg₁)) g₁ := by
        simp [sStart, hg₁]
      have hs2 : sStart g₂ = prefixWeight (bs[smallBinIdx g₁]'(hsmallBinIdx_lt g₁ hg₁)) g₂ := by
        simp [sStart, hg₂, hbi]
      have hw1g := hw1 g₁; have hw2g := hw1 g₂
      omega
    · simp only [cPos, hg₁, hg₂, ↓reduceDIte, Fin.ext_iff] at hpos
      have := hsmallBinIdx_lt g₁ hg₁; omega
    · simp only [cPos, hg₁, hg₂, ↓reduceDIte, Fin.ext_iff] at hpos
      have := hsmallBinIdx_lt g₂ hg₂; omega
    · simp only [cPos, hg₁, hg₂, ↓reduceDIte, Fin.ext_iff] at hpos
      have hlp_val := Nat.add_left_cancel hpos
      have hlp_eq := lpEquiv.injective (Fin.ext hlp_val)
      exact congrArg (fun p : LargePair ↦ p.1.1) hlp_eq

/-- Conjugate a `LayerSchedule` by a permutation `σ : Equiv.Perm (Fin n)` of token positions
(used on the final layer to place output gate `0` at token position `0`). -/
@[expose] def LayerSchedule.permutePos {n H m : ℕ} {w : Fin m → ℕ}
    (S : LayerSchedule n H m w) (σ : Equiv.Perm (Fin n)) : LayerSchedule n H m w where
  numChunks := S.numChunks
  hnumChunks_pos := S.hnumChunks_pos
  hsmall_one := S.hsmall_one
  chunkPos g c := σ (S.chunkPos g c)
  smallStart := S.smallStart
  hsmall_fit := S.hsmall_fit
  wirePos g e := σ (S.wirePos g e)
  wireSlot := S.wireSlot
  hwirePos_small g hw e := by
    have h := S.hwirePos_small g hw e; exact ⟨congrArg σ h.1, h.2⟩
  hwirePos_large g hw e := by
    obtain ⟨hc, hp, hs⟩ := S.hwirePos_large g hw e
    exact ⟨hc, congrArg σ hp, hs⟩
  hwire_inj g₁ e₁ g₂ e₂ hp hs := S.hwire_inj g₁ e₁ g₂ e₂ (σ.injective hp) hs
  hlarge_disj_small g₁ hw₁ c g₂ hw₂ h := S.hlarge_disj_small g₁ hw₁ c g₂ hw₂ (σ.injective h)
  hlarge_inj g₁ hw₁ c₁ g₂ hw₂ c₂ h := S.hlarge_inj g₁ hw₁ c₁ g₂ hw₂ c₂ (σ.injective h)
  outSlot := S.outSlot
  hout_large := S.hout_large
  hout_inj g₁ g₂ hp hs := S.hout_inj g₁ g₂ (σ.injective hp) hs

theorem LayerSchedule.permutePos_chunkPos {n H m : ℕ} {w : Fin m → ℕ}
    (S : LayerSchedule n H m w) (σ : Equiv.Perm (Fin n)) (g : Fin m)
    (c : Fin (S.numChunks g)) :
    (S.permutePos σ).chunkPos g c = σ (S.chunkPos g c) := rfl

end Papers.arxiv_2412_02975
end
