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
public import Papers.arxiv_2412_02975.SymmetricCircuitsDefs
import Papers.arxiv_2412_02975.Retrieval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Encoder Simulation of Constant-Depth Symmetric Circuits (`arXiv:2412.02975`, Appendix B)

This module proves the main simulation theorem and contrapositive lower-bound transfer of
Appendix B of Chen–Peng–Wu (`arXiv:2412.02975`):

- `encoder_simulates_symmetric_circuit`: any depth-`L` (`L ≥ 1`), `s`-wire layered symmetric
  Boolean circuit on `n ≥ 2` inputs is simulated exactly by a `(6 * L)`-layer non-uniform
  encoder-only Transformer with `H = 5 * s / n + 1` attention heads, head dimension
  `d = 2 * Nat.clog 2 (n + s + 2) + H + 4`, and precision `p = Nat.clog 2 (n + s + 2) + 3`.
- `encoder_lb_implies_sym_circuit_lb`: contrapositive lower-bound transfer from encoder-only
  Transformers to constant-depth layered symmetric Boolean circuits.
-/

public section

namespace Papers.arxiv_2412_02975

/-- **Appendix B (Encoder Simulation of Constant-Depth Symmetric Circuits)**:
For any depth-`L` (`L ≥ 1`) layered symmetric Boolean circuit `C` on `n ≥ 2` inputs with
`s = C.wireCount` wires, there exists a `(6 * L)`-layer non-uniform encoder-only Transformer `T`
with
- `H = 5 * s / n + 1` attention heads (`O(s / n + 1)`),
- head dimension `d = 2 * Nat.clog 2 (n + s + 2) + H + 4` (`O(s / n + log(n + s))`),
- precision `p = Nat.clog 2 (n + s + 2) + 3` (`O(log(n + s))`, `f = 0`),
together with position-wise input-bit embeddings `emb` and readout `readout` from position `0`,
that computes `C.eval hL` exactly on all inputs `x : Fin n → Bool`. -/
theorem encoder_simulates_symmetric_circuit {n L : ℕ} (hn : 2 ≤ n) (hL : 0 < L)
    (C : LayeredSymCircuit n L) :
    let s := C.wireCount
    let H := 5 * s / n + 1
    let B := Nat.clog 2 (n + s + 2)
    let d := 2 * B + H + 4
    let p := B + 3
    ∃ (T : NonUniformTransformer n (6 * L) H d p 0)
      (emb : Fin n → Bool → Fin (H * d) → ℝ)
      (readout : (Fin (H * d) → ℝ) → Bool),
      NonUniformEncoderSolvesCircuit C hL T emb readout (by omega) := by
  classical
  dsimp only
  let s := C.wireCount
  let H := 5 * s / n + 1
  let B := Nat.clog 2 (n + s + 2)
  let d := 2 * B + H + 4
  let p := B + 3
  have hH_pos : 1 ≤ H := Nat.succ_pos _
  have hd_ge : 2 * B + 1 ≤ d := by omega
  have hHd_pos : 0 < H * d := Nat.mul_pos hH_pos (by omega)
  have hpowB : n + s + 2 ≤ 2 ^ B := Nat.le_pow_clog (by norm_num) (n + s + 2)
  have hB_ge : 2 ≤ B := by
    by_contra hlt
    have hle1 : B ≤ 1 := by omega
    have : 2 ^ B ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle1
    omega
  let τ : ℝ := ((B + 2 : ℕ) : ℝ) * Real.log 2
  have hτ_nonneg : 0 ≤ τ := by
    have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hτ_ge : ∀ Vmax : ℕ, Vmax ≤ s →
      ((0 + Nat.clog 2 (Vmax + 1) + 2 : ℕ) : ℝ) * Real.log 2 ≤ τ := by
    intro Vmax hV
    have hlog_le : Nat.clog 2 (Vmax + 1) ≤ B := Nat.clog_mono_right 2 (by omega)
    have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hcast : ((0 + Nat.clog 2 (Vmax + 1) + 2 : ℕ) : ℝ) ≤ ((B + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 + Nat.clog 2 (Vmax + 1) + 2 ≤ B + 2 by omega)
    exact mul_le_mul_of_nonneg_right hcast hlog2
  -- Build a `LayerSchedule` for every circuit layer `ℓ : Fin L`, conjugating layer `L - 1` so
  -- output gate `0` lives at position `0`.
  let rawSched (ℓ : Fin L) : LayerSchedule n H (C.numGates ℓ) (C.fanIn ℓ) :=
    buildLayerSchedule hn (C.fanIn ℓ) (C.hfanIn ℓ) (C.layerWires_le_wireCount ℓ)
  let sched (ℓ : Fin L) : LayerSchedule n H (C.numGates ℓ) (C.fanIn ℓ) :=
    if hlast : ℓ.val = L - 1 then
      let S := rawSched ℓ
      let g0 : Fin (C.numGates ℓ) := ⟨0, C.hnumGates ℓ⟩
      S.permutePos (Equiv.swap ⟨0, by omega⟩ (S.chunkPos g0 ⟨0, S.hnumChunks_pos g0⟩))
    else rawSched ℓ
  -- Helper: canonical position and slot of level `k` (`0 ≤ k ≤ L`) wire `g : Fin (C.layerWidth k)`.
  let levelPos (k : ℕ) (g : Fin (C.layerWidth k)) : Fin n :=
    if hk0 : k = 0 then Fin.cast (by rw [hk0]; exact C.layerWidth_zero) g
    else if hkL : k ≤ L then
      let ℓ : Fin L := ⟨k - 1, by omega⟩
      let g' : Fin (C.numGates ℓ) := Fin.cast (C.layerWidth_of_pos_le hk0 hkL) g
      (sched ℓ).chunkPos g' ⟨0, (sched ℓ).hnumChunks_pos g'⟩
    else ⟨0, by omega⟩
  let levelSlot (k : ℕ) (g : Fin (C.layerWidth k)) : Fin H :=
    if hk0 : k = 0 then ⟨0, hH_pos⟩
    else if hkL : k ≤ L then
      let ℓ : Fin L := ⟨k - 1, by omega⟩
      let g' : Fin (C.numGates ℓ) := Fin.cast (C.layerWidth_of_pos_le hk0 hkL) g
      (sched ℓ).outSlot g'
    else ⟨0, hH_pos⟩
  -- Slot coordinates inside `Fin (H * d)` for a token vector.
  let biasIdx : Fin (H * d) := ⟨0, hHd_pos⟩
  have hbias_eq : biasIdx = finProdFinEquiv (⟨0, hH_pos⟩, ⟨0, by omega⟩) := by
    apply Fin.ext; simp [biasIdx, finProdFinEquiv]
  let slotIdx (u : Fin H) : Fin (H * d) :=
    finProdFinEquiv (⟨0, hH_pos⟩, ⟨1 + u.val, by omega⟩)
  have hslotIdx_ne_bias : ∀ u : Fin H, slotIdx u ≠ biasIdx := by
    intro u h
    rw [hbias_eq] at h
    have hv := congrArg (fun q : Fin H × Fin d ↦ q.2.val) (finProdFinEquiv.injective h)
    dsimp only at hv; omega
  let mkStateVec (vals : Fin H → ℝ) : Fin (H * d) → ℝ := fun idx ↦
    if idx = biasIdx then 1
    else if h0 : (finProdFinEquiv.symm idx).1.val = 0 ∧
        1 ≤ (finProdFinEquiv.symm idx).2.val ∧
        (finProdFinEquiv.symm idx).2.val < 1 + H then
      vals ⟨(finProdFinEquiv.symm idx).2.val - 1, by omega⟩
    else 0
  have hmkStateVec_bias : ∀ vals, mkStateVec vals biasIdx = 1 := fun _ ↦ by simp [mkStateVec]
  have hmkStateVec_slot : ∀ vals (u : Fin H), mkStateVec vals (slotIdx u) = vals u := by
    intro vals u
    have hne := hslotIdx_ne_bias u
    simp only [mkStateVec, hne, ↓reduceIte, slotIdx, Equiv.symm_apply_apply]
    have hcond : (⟨0, hH_pos⟩ : Fin H).val = 0 ∧ 1 ≤ (⟨1 + u.val, by omega⟩ : Fin d).val ∧
        (⟨1 + u.val, by omega⟩ : Fin d).val < 1 + H :=
      ⟨rfl, by dsimp only; omega, by have := u.isLt; dsimp only; omega⟩
    simp only [hcond, and_self, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp only; omega
  have hnumGates_le_s : ∀ ℓ : Fin L, C.numGates ℓ ≤ s := by
    intro ℓ
    calc C.numGates ℓ = ∑ _g : Fin (C.numGates ℓ), 1 := by simp
      _ ≤ ∑ g : Fin (C.numGates ℓ), C.fanIn ℓ g := Finset.sum_le_sum fun g _ ↦ C.hfanIn ℓ g
      _ ≤ s := C.layerWires_le_wireCount ℓ
  -- Lookup helpers for circuit layer `ℓ : Fin L`
  let wireAt (ℓ : Fin L) (r : Fin n) (h : Fin H) :
      Option ((g : Fin (C.numGates ℓ)) × Fin (C.fanIn ℓ g)) :=
    if hex : ∃ (g : Fin (C.numGates ℓ)) (e : Fin (C.fanIn ℓ g)),
        (sched ℓ).wirePos g e = r ∧ (sched ℓ).wireSlot g e = h then
      some ⟨hex.choose, hex.choose_spec.choose⟩
    else none
  let largeChunkAt (ℓ : Fin L) (r : Fin n) :
      Option ((g : Fin (C.numGates ℓ)) × Fin ((sched ℓ).numChunks g)) :=
    if hex : ∃ (g : Fin (C.numGates ℓ)) (_ : H < C.fanIn ℓ g) (c : Fin ((sched ℓ).numChunks g)),
        (sched ℓ).chunkPos g c = r then
      some ⟨hex.choose, hex.choose_spec.choose_spec.choose⟩
    else none
  -- Define the 6 explicit Transformer sublayers `layer0 .. layer5` for each circuit layer `ℓ`.
  let layer0 (ℓ : Fin L) : NonUniformTransformerLayer n H d :=
    { heads := fun h ↦
        mkConstKeyHead τ
          (fun r ↦ match wireAt ℓ r h with
            | some ⟨g, e⟩ =>
              let prevG : Fin (C.layerWidth ℓ.val) :=
                Fin.cast (C.layerWidth_eq_prev ℓ.isLt).symm (C.wires ℓ g e)
              natBits B (levelPos ℓ.val prevG).val
            | none => natBits B n)
          (fun t ↦ natBits B t.val)
          (fun _t c ↦ if hc : c.val < H then some (slotIdx ⟨c.val, hc⟩) else none)
      mlp := fun r _prev attn ↦
        let bitOf (g : Fin (C.numGates ℓ)) (e : Fin (C.fanIn ℓ g)) : ℝ :=
          let prevG : Fin (C.layerWidth ℓ.val) :=
            Fin.cast (C.layerWidth_eq_prev ℓ.isLt).symm (C.wires ℓ g e)
          attn (finProdFinEquiv ((sched ℓ).wireSlot g e, ⟨(levelSlot ℓ.val prevG).val, by omega⟩))
        match largeChunkAt ℓ r with
        | some ⟨g, c⟩ =>
          let psum : ℝ := ∑ e ∈ Finset.univ.filter (fun e : Fin (C.fanIn ℓ g) ↦ e.val / H = c.val),
            bitOf g e
          mkStateVec (fun u ↦ if u.val = 0 then psum else 0)
        | none =>
          mkStateVec fun u ↦
            ∑ g ∈ Finset.univ.filter (fun g : Fin (C.numGates ℓ) ↦
                C.fanIn ℓ g ≤ H ∧ (sched ℓ).chunkPos g ⟨0, (sched ℓ).hnumChunks_pos g⟩ = r ∧
                (sched ℓ).outSlot g = u),
              ∑ e : Fin (C.fanIn ℓ g), bitOf g e }
  let layer1 (ℓ : Fin L) : NonUniformTransformerLayer n H d :=
    { heads := fun _h ↦
        mkConstKeyHead τ
          (fun r ↦ match largeChunkAt ℓ r with
            | some ⟨g, _⟩ => natBits B g.val
            | none => natBits B (C.numGates ℓ))
          (fun t ↦ match largeChunkAt ℓ t with
            | some ⟨g, _⟩ => natBits B g.val
            | none => natBits B (C.numGates ℓ + 1))
          (fun _t c ↦ if c.val = 0 then some (slotIdx ⟨0, hH_pos⟩) else none)
      mlp := fun r prev attn ↦
        match largeChunkAt ℓ r with
        | some ⟨g, c⟩ =>
          if c.val = 0 then
            let avg := attn (finProdFinEquiv (⟨0, hH_pos⟩, ⟨0, by omega⟩))
            mkStateVec (fun u ↦ if u.val = 0 then avg * ((sched ℓ).numChunks g : ℝ) else 0)
          else prev
        | none => prev }
  let layer2 (ℓ : Fin L) : NonUniformTransformerLayer n H d :=
    { heads := fun _h ↦
        mkConstKeyHead τ
          (fun r ↦ match largeChunkAt ℓ r with
            | some ⟨g, _⟩ => natBits B ((sched ℓ).chunkPos g ⟨0, (sched ℓ).hnumChunks_pos g⟩).val
            | none => natBits B n)
          (fun t ↦ natBits B t.val)
          (fun _t c ↦ if c.val = 0 then some (slotIdx ⟨0, hH_pos⟩) else none)
      mlp := fun r prev attn ↦
        match largeChunkAt ℓ r with
        | some ⟨_g, _c⟩ =>
          let Sval := attn (finProdFinEquiv (⟨0, hH_pos⟩, ⟨0, by omega⟩))
          mkStateVec (fun _u ↦ Sval)
        | none =>
          mkStateVec fun u ↦
            ∑ g ∈ Finset.univ.filter (fun g : Fin (C.numGates ℓ) ↦
                C.fanIn ℓ g ≤ H ∧ (sched ℓ).chunkPos g ⟨0, (sched ℓ).hnumChunks_pos g⟩ = r ∧
                (sched ℓ).smallStart g ≤ u.val ∧ u.val < (sched ℓ).smallStart g + C.fanIn ℓ g),
              prev (slotIdx ((sched ℓ).outSlot g)) }
  let layer3 (ℓ : Fin L) : NonUniformTransformerLayer n H d :=
    { heads := fun _h ↦
        mkConstKeyHead τ (fun _ ↦ natBits B 0) (fun _ ↦ natBits B 1) (fun _ _ ↦ none)
      mlp := fun r prev _attn ↦
        let tTarget (u : Fin H) : ℕ :=
          match largeChunkAt ℓ r with
          | some ⟨_g, c⟩ => c.val * H + u.val + 1
          | none =>
            if hex : ∃ g : Fin (C.numGates ℓ), C.fanIn ℓ g ≤ H ∧
                (sched ℓ).chunkPos g ⟨0, (sched ℓ).hnumChunks_pos g⟩ = r ∧
                (sched ℓ).smallStart g ≤ u.val ∧ u.val < (sched ℓ).smallStart g + C.fanIn ℓ g then
              u.val - (sched ℓ).smallStart hex.choose + 1
            else 1
        fun idx ↦
          if idx = biasIdx then 1
          else
            let hc := finProdFinEquiv.symm idx
            let u := hc.1
            let Sval := prev (slotIdx u)
            let t := tTarget u
            if hc.2.val = 1 then max (Sval - ((t : ℝ) - 1)) 0
            else if hc.2.val = 2 then max (Sval - (t : ℝ)) 0
            else if hc.2.val = 3 then max (Sval - ((t : ℝ) + 1)) 0
            else if hc.2.val = 4 then max (Sval + 1) 0
            else if hc.2.val = 5 then max Sval 0
            else if hc.2.val = 6 then max (Sval - 1) 0
            else 0 }
  let layer4 (ℓ : Fin L) : NonUniformTransformerLayer n H d :=
    { heads := fun _h ↦
        mkConstKeyHead τ (fun _ ↦ natBits B 0) (fun _ ↦ natBits B 1) (fun _ _ ↦ none)
      mlp := fun r prev _attn ↦
        let indAt (u : Fin H) : ℝ :=
          prev (finProdFinEquiv (u, ⟨1, by omega⟩)) -
            2 * prev (finProdFinEquiv (u, ⟨2, by omega⟩)) +
            prev (finProdFinEquiv (u, ⟨3, by omega⟩))
        let indZeroAt (u : Fin H) : ℝ :=
          prev (finProdFinEquiv (u, ⟨4, by omega⟩)) -
            2 * prev (finProdFinEquiv (u, ⟨5, by omega⟩)) +
            prev (finProdFinEquiv (u, ⟨6, by omega⟩))
        match largeChunkAt ℓ r with
        | some ⟨g, c⟩ =>
          let chunkVal : ℝ :=
            (if c.val = 0 then
              indZeroAt ⟨0, hH_pos⟩ * (if C.sym ℓ g 0 then 1 else 0)
             else 0) +
            ∑ u : Fin H,
              let t := c.val * H + u.val + 1
              if t ≤ C.fanIn ℓ g then indAt u * (if C.sym ℓ g t then 1 else 0) else 0
          mkStateVec (fun u ↦ if u.val = 0 then chunkVal else 0)
        | none =>
          mkStateVec fun u ↦
            if hex : ∃ g : Fin (C.numGates ℓ), C.fanIn ℓ g ≤ H ∧
                (sched ℓ).chunkPos g ⟨0, (sched ℓ).hnumChunks_pos g⟩ = r ∧
                (sched ℓ).smallStart g ≤ u.val ∧ u.val < (sched ℓ).smallStart g + C.fanIn ℓ g then
              let g := hex.choose
              let t := u.val - (sched ℓ).smallStart g + 1
              (if t = 1 then indZeroAt u * (if C.sym ℓ g 0 then 1 else 0) else 0) +
                indAt u * (if C.sym ℓ g t then 1 else 0)
            else 0 }
  let layer5 (ℓ : Fin L) : NonUniformTransformerLayer n H d :=
    { heads := fun _h ↦
        mkConstKeyHead τ
          (fun r ↦ match largeChunkAt ℓ r with
            | some ⟨g, _⟩ => natBits B g.val
            | none => natBits B (C.numGates ℓ))
          (fun t ↦ match largeChunkAt ℓ t with
            | some ⟨g, _⟩ => natBits B g.val
            | none => natBits B (C.numGates ℓ + 1))
          (fun _t c ↦ if c.val = 0 then some (slotIdx ⟨0, hH_pos⟩) else none)
      mlp := fun r prev attn ↦
        match largeChunkAt ℓ r with
        | some ⟨g, c⟩ =>
          if c.val = 0 then
            let avg := attn (finProdFinEquiv (⟨0, hH_pos⟩, ⟨0, by omega⟩))
            mkStateVec (fun u ↦ if u.val = 0 then avg * ((sched ℓ).numChunks g : ℝ) else 0)
          else mkStateVec (fun _ ↦ 0)
        | none =>
          mkStateVec fun u ↦
            ∑ g ∈ Finset.univ.filter (fun g : Fin (C.numGates ℓ) ↦
                C.fanIn ℓ g ≤ H ∧ (sched ℓ).chunkPos g ⟨0, (sched ℓ).hnumChunks_pos g⟩ = r ∧
                (sched ℓ).outSlot g = u),
              ∑ off : Fin (C.fanIn ℓ g),
                if hw : C.fanIn ℓ g ≤ H then
                  prev (slotIdx ⟨(sched ℓ).smallStart g + off.val, by
                    have := (sched ℓ).hsmall_fit g hw; have := off.isLt; omega⟩)
                else 0 }
  let circuitLayers (ℓ : Fin L) (sub : Fin 6) : NonUniformTransformerLayer n H d :=
    match sub.val with
    | 0 => layer0 ℓ
    | 1 => layer1 ℓ
    | 2 => layer2 ℓ
    | 3 => layer3 ℓ
    | 4 => layer4 ℓ
    | _ => layer5 ℓ
  -- Stack the `6 * L` layers into `T`
  let T : NonUniformTransformer n (6 * L) H d p 0 :=
    { layers := fun idx ↦
        circuitLayers ⟨idx.val / 6, by omega⟩ ⟨idx.val % 6, Nat.mod_lt _ (by omega)⟩ }
  let emb : Fin n → Bool → Fin (H * d) → ℝ :=
    fun _i b ↦ mkStateVec fun u ↦ if u.val = 0 then (if b then 1 else 0) else 0
  let lastGate0 : Fin (C.numGates ⟨L - 1, by omega⟩) := ⟨0, C.hnumGates ⟨L - 1, by omega⟩⟩
  let outSlotFinal : Fin H := (sched ⟨L - 1, by omega⟩).outSlot lastGate0
  let readout : (Fin (H * d) → ℝ) → Bool := fun v ↦ decide (1 / 2 ≤ v (slotIdx outSlotFinal))
  refine ⟨T, emb, readout, fun x ↦ ?_⟩
  let x₀ : Fin n → Fin (H * d) → ℝ := fun i ↦ emb i (x i)
  let X (k : ℕ) (hk : k ≤ 6 * L) : Fin n → Fin (H * d) → ℝ := evalLayers false T x₀ k hk
  -- Key invariant across circuit layers `k = 0 .. L`.
  have hinv_layer : ∀ k : ℕ, (hk : k ≤ L) →
      (∀ t : Fin n, X (6 * k) (by omega) t biasIdx = 1) ∧
      (∀ (t : Fin n) (u : Fin H),
        ∃ b : ℕ, b ≤ 1 ∧ X (6 * k) (by omega) t (slotIdx u) = (b : ℝ)) ∧
      (∀ g : Fin (C.layerWidth k),
        X (6 * k) (by omega) (levelPos k g) (slotIdx (levelSlot k g)) =
          if C.evalLayer x k g then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hX0 : X 0 (by omega) = x₀ := evalLayers_zero false T x₀
      refine ⟨fun t ↦ by rw [hX0]; dsimp only [x₀, emb]; simp only [hmkStateVec_bias],
        fun t u ↦ by
          rw [hX0]; dsimp only [x₀, emb]; simp_rw [hmkStateVec_slot]
          by_cases hu : u.val = 0
          · simp only [hu, ↓reduceIte]
            cases x t <;> [exact ⟨0, by omega, by simp⟩; exact ⟨1, by omega, by simp⟩]
          · exact ⟨0, by omega, by simp [hu]⟩,
        fun g ↦ by
          rw [hX0]; dsimp only [x₀, emb]
          have hpos0 : levelPos 0 g = Fin.cast C.layerWidth_zero g := by simp [levelPos]
          have hslot0 : levelSlot 0 g = ⟨0, hH_pos⟩ := by simp [levelSlot]
          rw [hpos0, hslot0, C.evalLayer_zero]
          simp only [hmkStateVec_slot, ↓reduceIte]⟩
    | succ k ih =>
      intro hkL
      have hk_lt : k < L := by omega
      obtain ⟨hbias_k, hbit_k, hval_k⟩ := ih (by omega)
      let ℓ : Fin L := ⟨k, hk_lt⟩
      let S := sched ℓ
      let m := C.numGates ℓ
      let w := C.fanIn ℓ
      have hnumGates_lt_B : m + 1 < 2 ^ B := by
        have := hnumGates_le_s ℓ; omega
      have hn_lt_B : n < 2 ^ B := by omega
      have hlayer_eq : ∀ sub : Fin 6,
          T.layers ⟨6 * k + sub.val, by omega⟩ = circuitLayers ℓ sub := by
        intro sub
        dsimp only [T]
        have hdiv : (6 * k + sub.val) / 6 = k := by omega
        have hmod : (6 * k + sub.val) % 6 = sub.val := by omega
        congr 1 <;> [exact Fin.ext hdiv; exact Fin.ext hmod]
      -- Step through the 6 sublayers `X0 → X1 → X2 → X3 → X4 → X5 → X6`:
      let X0 := X (6 * k) (by omega)
      let X1 := X (6 * k + 1) (by omega)
      let X2 := X (6 * k + 2) (by omega)
      let X3 := X (6 * k + 3) (by omega)
      let X4 := X (6 * k + 4) (by omega)
      let X5 := X (6 * k + 5) (by omega)
      let X6 := X (6 * (k + 1)) (by omega)
      have hX1_def : X1 = evalLayer p 0 false (layer0 ℓ) X0 := by
        dsimp only [X1, X0, X]; rw [evalLayers_succ]; congr 1; exact hlayer_eq ⟨0, by omega⟩
      have hX2_def : X2 = evalLayer p 0 false (layer1 ℓ) X1 := by
        dsimp only [X2, X1, X]; rw [evalLayers_succ]; congr 1; exact hlayer_eq ⟨1, by omega⟩
      have hX3_def : X3 = evalLayer p 0 false (layer2 ℓ) X2 := by
        dsimp only [X3, X2, X]; rw [evalLayers_succ]; congr 1; exact hlayer_eq ⟨2, by omega⟩
      have hX4_def : X4 = evalLayer p 0 false (layer3 ℓ) X3 := by
        dsimp only [X4, X3, X]; rw [evalLayers_succ]; congr 1; exact hlayer_eq ⟨3, by omega⟩
      have hX5_def : X5 = evalLayer p 0 false (layer4 ℓ) X4 := by
        dsimp only [X5, X4, X]; rw [evalLayers_succ]; congr 1; exact hlayer_eq ⟨4, by omega⟩
      have hX6_def : X6 = evalLayer p 0 false (layer5 ℓ) X5 := by
        dsimp only [X6, X5, X]
        rw [show evalLayers false T x₀ (6 * (k + 1)) (by omega) =
          evalLayers false T x₀ ((6 * k + 5) + 1) (by omega) by congr 1]
        rw [evalLayers_succ]; congr 1; exact hlayer_eq ⟨5, by omega⟩
      -- Define wire sum `gateSum g` for every gate `g : Fin m`
      let wireBit (g : Fin m) (e : Fin (w g)) : ℕ :=
        if C.evalLayer x k (Fin.cast (C.layerWidth_eq_prev hk_lt).symm (C.wires ℓ g e))
        then 1 else 0
      let gateSum (g : Fin m) : ℕ := ∑ e : Fin (w g), wireBit g e
      have hgateSum_le : ∀ g : Fin m, gateSum g ≤ w g := fun g ↦ by
        calc gateSum g ≤ ∑ _e : Fin (w g), 1 :=
              Finset.sum_le_sum fun e _ ↦ by dsimp only [wireBit]; split_ifs <;> omega
          _ = w g := by simp
      have hw_le_s : ∀ g : Fin m, w g ≤ s := fun g ↦
        le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ g))
          (C.layerWires_le_wireCount ℓ)
      -- Helper: `largeChunkAt ℓ` characterization
      have hlargeChunk_some : ∀ (g : Fin m) (hw : H < w g) (c : Fin (S.numChunks g)),
          largeChunkAt ℓ (S.chunkPos g c) = some ⟨g, c⟩ := by
        intro g hw c
        have hex : ∃ (g' : Fin (C.numGates ℓ)) (_ : H < C.fanIn ℓ g')
            (c' : Fin ((sched ℓ).numChunks g')), (sched ℓ).chunkPos g' c' = S.chunkPos g c :=
          ⟨g, hw, c, rfl⟩
        simp only [largeChunkAt, hex, ↓reduceDIte]
        have hspec := hex.choose_spec.choose_spec.choose_spec
        have hlt := hex.choose_spec.choose
        obtain ⟨hg_eq, hc_eq⟩ := S.hlarge_inj hex.choose hlt _ g hw c hspec
        have hsig : ∀ (g₁ : Fin (C.numGates ℓ)) (c₁ : Fin ((sched ℓ).numChunks g₁)),
            g₁ = g → c₁.val = c.val →
            (⟨g₁, c₁⟩ : (g' : Fin (C.numGates ℓ)) × Fin ((sched ℓ).numChunks g')) = ⟨g, c⟩ := by
          rintro _ c₁ rfl hc
          exact congrArg (Sigma.mk _) (Fin.ext hc)
        exact congrArg some (hsig _ _ hg_eq hc_eq)
      have hlargeChunk_none_of_not : ∀ r : Fin n,
          (¬ ∃ (g' : Fin m) (_ : H < w g') (c' : Fin (S.numChunks g')), S.chunkPos g' c' = r) →
          largeChunkAt ℓ r = none := by
        intro r hno
        dsimp only [m, w, S] at hno
        simp only [largeChunkAt, hno, ↓reduceDIte]
      have hlargeChunk_none_of_small : ∀ (g : Fin m) (hw : w g ≤ H),
          largeChunkAt ℓ (S.chunkPos g ⟨0, S.hnumChunks_pos g⟩) = none := by
        intro g hw
        apply hlargeChunk_none_of_not
        rintro ⟨g', hw', c', hpos⟩
        exact S.hlarge_disj_small g' hw' c' g hw hpos
      -- **Sublayer 0**: Every wire `(g, e)` is retrieved accurately by head `S.wireSlot g e` at
      -- position `S.wirePos g e`.
      have hsub0_wire : ∀ (g : Fin m) (e : Fin (w g)),
          let prevG : Fin (C.layerWidth k) :=
            Fin.cast (C.layerWidth_eq_prev hk_lt).symm (C.wires ℓ g e)
          evalAttn p 0 false (layer0 ℓ) X0 (S.wirePos g e)
            (finProdFinEquiv (S.wireSlot g e, ⟨(levelSlot k prevG).val, by omega⟩)) =
            (wireBit g e : ℝ) := by
        intro g e prevG
        rw [evalAttn_apply, Equiv.symm_apply_apply]
        let r := S.wirePos g e
        let h := S.wireSlot g e
        let jMatch := levelPos k prevG
        let cSlot : Fin d := ⟨(levelSlot k prevG).val, by omega⟩
        have hwireAt : wireAt ℓ r h = some ⟨g, e⟩ := by
          have hex : ∃ (g' : Fin (C.numGates ℓ)) (e' : Fin (C.fanIn ℓ g')),
              (sched ℓ).wirePos g' e' = r ∧ (sched ℓ).wireSlot g' e' = h := ⟨g, e, rfl, rfl⟩
          simp only [wireAt, hex, ↓reduceDIte]
          have hspec := hex.choose_spec.choose_spec
          obtain ⟨hg_eq, he_eq⟩ :=
            S.hwire_inj hex.choose hex.choose_spec.choose g e hspec.1 hspec.2
          have hsig : ∀ (g₁ : Fin (C.numGates ℓ)) (e₁ : Fin (C.fanIn ℓ g₁)),
              g₁ = g → e₁.val = e.val →
              (⟨g₁, e₁⟩ : (g' : Fin (C.numGates ℓ)) × Fin (C.fanIn ℓ g')) = ⟨g, e⟩ := by
            rintro _ e₁ rfl he
            exact congrArg (Sigma.mk _) (Fin.ext he)
          exact congrArg some (hsig _ _ hg_eq he_eq)
        refine evalHead_retrieval_unique (p := p) (f := 0) (causal := false)
          ((layer0 ℓ).heads h) X0 r jMatch cSlot
          (by simp [attnMask_false_eq]) (wireBit g e) 1 ?_ ?_
          (by simp only [pow_zero, mul_one]; have : 2 ^ 3 ≤ 2 ^ p :=
                Nat.pow_le_pow_right (by norm_num) (show 3 ≤ p by omega); omega)
          (by simp only [pow_zero, mul_one]
              have hle : wireBit g e ≤ 1 := by dsimp only [wireBit]; split_ifs <;> omega
              have : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (show 3 ≤ p by omega)
              omega)
        · refine ⟨?_, ?_⟩
          · dsimp only [layer0]
            rw [attnScore_mkConstKeyHead hH_pos hd_ge τ _ _ _ X0 r jMatch
              (hbias_k r) (hbias_k jMatch)]
            simp only [hwireAt]
            exact binaryKey_inner_eq_zero τ _
          · dsimp only [layer0]
            rw [mulVec_V_mkConstKeyHead τ _ _ _ jMatch (X0 jMatch) cSlot]
            have hcH : cSlot.val < H := (levelSlot k prevG).isLt
            simp only [hcH, ↓reduceDIte]
            have hv : X0 jMatch (slotIdx ⟨cSlot.val, hcH⟩) =
                if C.evalLayer x k prevG then 1 else 0 := hval_k prevG
            rw [hv]; dsimp only [wireBit]; split_ifs <;> simp
        · intro t _ htne
          obtain ⟨bt, hbt1, hbt_eq⟩ := hbit_k t (levelSlot k prevG)
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [layer0]
            rw [attnScore_mkConstKeyHead hH_pos hd_ge τ _ _ _ X0 r t (hbias_k r) (hbias_k t)]
            simp only [hwireAt]
            have hne_bits : natBits B jMatch.val ≠ natBits B t.val := by
              intro heq
              have hveq := (natBits_eq_iff (lt_trans jMatch.isLt hn_lt_B)
                (lt_trans t.isLt hn_lt_B)).mp heq
              exact htne (Fin.ext hveq.symm)
            have h1 := binaryKey_inner_le_neg hτ_nonneg hne_bits
            have h2 := hτ_ge 1 (le_trans (C.hfanIn ℓ g) (hw_le_s g))
            linarith
          · dsimp only [layer0]
            rw [mulVec_V_mkConstKeyHead τ _ _ _ t (X0 t) cSlot]
            have hcH : cSlot.val < H := (levelSlot k prevG).isLt
            simp only [hcH, ↓reduceDIte]
            have : X0 t (slotIdx ⟨cSlot.val, hcH⟩) = (bt : ℝ) := hbt_eq
            rw [this]; positivity
          · dsimp only [layer0]
            rw [mulVec_V_mkConstKeyHead τ _ _ _ t (X0 t) cSlot]
            have hcH : cSlot.val < H := (levelSlot k prevG).isLt
            simp only [hcH, ↓reduceDIte]
            have : X0 t (slotIdx ⟨cSlot.val, hcH⟩) = (bt : ℝ) := hbt_eq
            rw [this]; exact_mod_cast hbt1
      -- After Sublayer 0 (`X1`): bias = 1 everywhere; small gates store `gateSum g`;
      -- large chunks store `chunkSum g c`.
      let chunkSum (g : Fin m) (c : Fin (S.numChunks g)) : ℕ :=
        ∑ e ∈ Finset.univ.filter (fun e : Fin (w g) ↦ e.val / H = c.val), wireBit g e
      have hchunkSum_sum : ∀ (g : Fin m) (hw : H < w g),
          (∑ c : Fin (S.numChunks g), chunkSum g c) = gateSum g := by
        intro g hw
        dsimp only [chunkSum, gateSum]
        rw [← Finset.sum_biUnion]
        · congr 1; ext e
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
          obtain ⟨hc, _, _⟩ := S.hwirePos_large g hw e
          exact ⟨⟨e.val / H, hc⟩, rfl⟩
        · intro c₁ _ c₂ _ hne
          rw [Function.onFun, Finset.disjoint_filter]
          intro e _ h1 h2; exact hne (Fin.ext (h1.symm.trans h2))
      have hX1_bias : ∀ t : Fin n, X1 t biasIdx = 1 := by
        intro t; rw [hX1_def, evalLayer_apply]; dsimp only [layer0]
        cases largeChunkAt ℓ t <;> simp only [hmkStateVec_bias]
      have hX1_small : ∀ (g : Fin m) (hw : w g ≤ H),
          X1 (S.chunkPos g ⟨0, S.hnumChunks_pos g⟩) (slotIdx (S.outSlot g)) = (gateSum g : ℝ) := by
        intro g hw
        rw [hX1_def, evalLayer_apply]; dsimp only [layer0]
        rw [hlargeChunk_none_of_small g hw]; dsimp only; simp only [hmkStateVec_slot]
        rw [Finset.sum_eq_single g]
        · rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hwp := (S.hwirePos_small g hw e).1
          rw [← hwp]
          exact hsub0_wire g e
        · intro g' hg' hne
          have hfilt := (Finset.mem_filter.mp hg').2
          exact absurd (S.hout_inj g' g hfilt.2.1 hfilt.2.2) hne
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hw, rfl, rfl⟩) hnot
      have hX1_large : ∀ (g : Fin m) (hw : H < w g) (c : Fin (S.numChunks g)),
          X1 (S.chunkPos g c) (slotIdx ⟨0, hH_pos⟩) = (chunkSum g c : ℝ) := by
        intro g hw c
        rw [hX1_def, evalLayer_apply]; dsimp only [layer0]
        rw [hlargeChunk_some g hw c]; dsimp only; simp only [hmkStateVec_slot]
        simp only [↓reduceIte, chunkSum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hdiv : e.val / H = c.val := (Finset.mem_filter.mp he).2
        obtain ⟨hc', hwp, _⟩ := S.hwirePos_large g hw e
        have hceq : (⟨e.val / H, hc'⟩ : Fin (S.numChunks g)) = c := Fin.ext hdiv
        rw [hceq] at hwp
        rw [← hwp]
        exact hsub0_wire g e
      have hX1_slot0_bound : ∀ t : Fin n, 0 ≤ X1 t (slotIdx ⟨0, hH_pos⟩) ∧
          X1 t (slotIdx ⟨0, hH_pos⟩) ≤ (s : ℝ) := by
        intro t
        by_cases hlg : ∃ (g : Fin m) (_ : H < w g) (c : Fin (S.numChunks g)), S.chunkPos g c = t
        · obtain ⟨g, hwg, c, rfl⟩ := hlg
          rw [hX1_large g hwg c]
          refine ⟨Nat.cast_nonneg _, ?_⟩
          have hle1 : chunkSum g c ≤ gateSum g := by
            rw [← hchunkSum_sum g hwg]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
          exact_mod_cast le_trans hle1 (le_trans (hgateSum_le g) (hw_le_s g))
        · rw [hX1_def, evalLayer_apply]; dsimp only [layer0]
          rw [hlargeChunk_none_of_not t hlg]; dsimp only; simp only [hmkStateVec_slot]
          have hsum_nat : (∑ g ∈ Finset.univ.filter (fun g : Fin m ↦
                w g ≤ H ∧ S.chunkPos g ⟨0, S.hnumChunks_pos g⟩ = t ∧ S.outSlot g = ⟨0, hH_pos⟩),
              ∑ e : Fin (w g),
                evalAttn p 0 false (layer0 ℓ) X0 t
                  (finProdFinEquiv (S.wireSlot g e,
                    ⟨(levelSlot k (Fin.cast (C.layerWidth_eq_prev hk_lt).symm (C.wires ℓ g e))).val,
                      by omega⟩))) =
              ((∑ g ∈ Finset.univ.filter (fun g : Fin m ↦
                w g ≤ H ∧ S.chunkPos g ⟨0, S.hnumChunks_pos g⟩ = t ∧ S.outSlot g = ⟨0, hH_pos⟩),
                gateSum g : ℕ) : ℝ) := by
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun g hg ↦ ?_
            have hfilt := (Finset.mem_filter.mp hg).2
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            have hwp := (S.hwirePos_small g hfilt.1 e).1
            rw [← hfilt.2.1, ← hwp]; exact hsub0_wire g e
          rw [hsum_nat]
          refine ⟨Nat.cast_nonneg _, ?_⟩
          have hle : (∑ g ∈ Finset.univ.filter (fun g : Fin m ↦
                w g ≤ H ∧ S.chunkPos g ⟨0, S.hnumChunks_pos g⟩ = t ∧ S.outSlot g = ⟨0, hH_pos⟩),
              gateSum g) ≤ s := by
            calc _ ≤ ∑ g : Fin m, gateSum g :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
              _ ≤ ∑ g : Fin m, w g := Finset.sum_le_sum fun g _ ↦ hgateSum_le g
              _ ≤ s := C.layerWires_le_wireCount ℓ
          exact_mod_cast hle
      -- **Sublayer 1**: Large-gate chunk partial sums averaged via `evalHead_retrieval_avg`,
      -- multiplied by `numChunks g` to obtain exact `gateSum g` at `S.chunkPos g 0`.
      have hX2_bias : ∀ t : Fin n, X2 t biasIdx = 1 := by
        intro t; rw [hX2_def, evalLayer_apply]; dsimp only [layer1]
        cases largeChunkAt ℓ t with
        | none => exact hX1_bias t
        | some q =>
          dsimp only
          split_ifs
          · simp only [hmkStateVec_bias]
          · exact hX1_bias t
      have hX2_small : ∀ (g : Fin m) (hw : w g ≤ H),
          X2 (S.chunkPos g ⟨0, S.hnumChunks_pos g⟩) (slotIdx (S.outSlot g)) = (gateSum g : ℝ) := by
        intro g hw
        rw [hX2_def, evalLayer_apply]; dsimp only [layer1]
        rw [hlargeChunk_none_of_small g hw]
        exact hX1_small g hw
      have hX2_large : ∀ (g : Fin m) (hw : H < w g),
          X2 (S.chunkPos g ⟨0, S.hnumChunks_pos g⟩) (slotIdx ⟨0, hH_pos⟩) = (gateSum g : ℝ) := by
        intro g hw
        rw [hX2_def, evalLayer_apply]; dsimp only [layer1]
        rw [hlargeChunk_some g hw ⟨0, S.hnumChunks_pos g⟩]
        simp only [↓reduceIte, hmkStateVec_slot]
        rw [evalAttn_apply, Equiv.symm_apply_apply]
        let r := S.chunkPos g ⟨0, S.hnumChunks_pos g⟩
        let M : Finset (Fin n) := Finset.univ.image (S.chunkPos g)
        have hM_inj : Function.Injective (S.chunkPos g) := fun c₁ c₂ h ↦
          Fin.ext (S.hlarge_inj g hw c₁ g hw c₂ h).2
        have hM_card : M.card = S.numChunks g := by
          rw [Finset.card_image_of_injective _ hM_inj, Finset.card_univ, Fintype.card_fin]
        have hM_card_le_n : M.card ≤ n :=
          le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
        let vFn (t : Fin n) : ℕ :=
          if ht : ∃ c : Fin (S.numChunks g), S.chunkPos g c = t then chunkSum g ht.choose else 0
        have hvFn_eq : ∀ c : Fin (S.numChunks g), vFn (S.chunkPos g c) = chunkSum g c := by
          intro c
          have hex : ∃ c' : Fin (S.numChunks g), S.chunkPos g c' = S.chunkPos g c := ⟨c, rfl⟩
          simp only [vFn, hex, ↓reduceDIte]
          rw [hM_inj hex.choose_spec]
        have hsum_v : ∑ t ∈ M, vFn t = gateSum g := by
          rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ hM_inj h)]
          simp_rw [hvFn_eq]
          exact hchunkSum_sum g hw
        have havg := evalHead_retrieval_avg (p := p) (f := 0) (causal := false)
          ((layer1 ℓ).heads ⟨0, hH_pos⟩)
          X1 r ⟨0, by omega⟩ M (by simp [attnMask_false_eq]) vFn s ?_ ?_
          (by simp only [pow_zero, mul_one]
              have h2p : 2 ^ p = 8 * 2 ^ B := by simp only [p, pow_add]; ring
              omega)
          (by simp only [pow_zero, mul_one, hsum_v]
              have h2p : 2 ^ p = 8 * 2 ^ B := by simp only [p, pow_add]; ring
              have := hgateSum_le g; have := hw_le_s g; omega)
        · rw [havg, ← Nat.cast_sum, hsum_v, hM_card]
          have hpos : (S.numChunks g : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (S.hnumChunks_pos g))
          exact div_mul_cancel₀ _ hpos
        · intro t ht
          rw [Finset.mem_image] at ht
          obtain ⟨c, _, rfl⟩ := ht
          refine ⟨?_, ?_⟩
          · dsimp only [layer1]
            rw [attnScore_mkConstKeyHead hH_pos hd_ge τ _ _ _ X1 r (S.chunkPos g c)
              (hX1_bias r) (hX1_bias _)]
            rw [hlargeChunk_some g hw ⟨0, S.hnumChunks_pos g⟩, hlargeChunk_some g hw c]
            exact binaryKey_inner_eq_zero τ _
          · dsimp only [layer1]
            rw [mulVec_V_mkConstKeyHead τ _ _ _ (S.chunkPos g c) (X1 _) ⟨0, by omega⟩]
            simp only [↓reduceIte, hvFn_eq c]
            exact hX1_large g hw c
        · intro t _ htM
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [layer1]
            rw [attnScore_mkConstKeyHead hH_pos hd_ge τ _ _ _ X1 r t (hX1_bias r) (hX1_bias t)]
            rw [hlargeChunk_some g hw ⟨0, S.hnumChunks_pos g⟩]
            have hne_key : natBits B g.val ≠
                (match largeChunkAt ℓ t with
                | some ⟨g', _⟩ => natBits B g'.val
                | none => natBits B (m + 1)) := by
              by_cases hlg : ∃ (g' : Fin m) (_ : H < w g') (c' : Fin (S.numChunks g')),
                  S.chunkPos g' c' = t
              · obtain ⟨g', hw', c', rfl⟩ := hlg
                rw [hlargeChunk_some g' hw' c']
                intro heqb
                have hg'lt : g'.val < 2 ^ B := lt_trans g'.isLt (by omega)
                have hglt : g.val < 2 ^ B := lt_trans g.isLt (by omega)
                have hgeq : g = g' := Fin.ext ((natBits_eq_iff hglt hg'lt).mp heqb)
                subst hgeq
                exact htM (Finset.mem_image.mpr ⟨c', Finset.mem_univ _, rfl⟩)
              · rw [hlargeChunk_none_of_not t hlg]
                intro heqb
                have hglt : g.val < 2 ^ B := lt_trans g.isLt (by omega)
                have := (natBits_eq_iff hglt hnumGates_lt_B).mp heqb
                have := g.isLt; omega
            have h1 := binaryKey_inner_le_neg hτ_nonneg hne_key
            have h2 := hτ_ge s le_rfl
            linarith
          · dsimp only [layer1]
            rw [mulVec_V_mkConstKeyHead τ _ _ _ t (X1 t) ⟨0, by omega⟩]
            simp only [↓reduceIte]
            exact (hX1_slot0_bound t).1
          · dsimp only [layer1]
            rw [mulVec_V_mkConstKeyHead τ _ _ _ t (X1 t) ⟨0, by omega⟩]
            simp only [↓reduceIte]
            exact (hX1_slot0_bound t).2
      have hX2_slot0_bound : ∀ t : Fin n, 0 ≤ X2 t (slotIdx ⟨0, hH_pos⟩) ∧
          X2 t (slotIdx ⟨0, hH_pos⟩) ≤ (s : ℝ) := by
        intro t
        by_cases hlg : ∃ (g : Fin m) (_ : H < w g) (c : Fin (S.numChunks g)), S.chunkPos g c = t
        · obtain ⟨g, hw, c, rfl⟩ := hlg
          by_cases hc0 : c.val = 0
          · have hc_eq : c = ⟨0, S.hnumChunks_pos g⟩ := Fin.ext hc0; subst hc_eq
            rw [hX2_large g hw]
            exact ⟨Nat.cast_nonneg _, by exact_mod_cast le_trans (hgateSum_le g) (hw_le_s g)⟩
          · rw [hX2_def, evalLayer_apply]; dsimp only [layer1]
            rw [hlargeChunk_some g hw c]; simp only [hc0, ↓reduceIte]
            exact hX1_slot0_bound _
        · rw [hX2_def, evalLayer_apply]; dsimp only [layer1]
          rw [hlargeChunk_none_of_not t hlg]
          exact hX1_slot0_bound t
      -- **Sublayer 2**: Distribute `gateSum g` to every chunk of large gate `g` (via unique
      -- retrieval from `S.chunkPos g 0`), and fan out each small gate `g`'s `gateSum g` to its
      -- `w g` slots.
      have hX3_bias : ∀ t : Fin n, X3 t biasIdx = 1 := by
        intro t; rw [hX3_def, evalLayer_apply]; dsimp only [layer2]
        cases largeChunkAt ℓ t <;> simp only [hmkStateVec_bias]
      have hX3_large : ∀ (g : Fin m) (hw : H < w g) (c : Fin (S.numChunks g)) (u : Fin H),
          X3 (S.chunkPos g c) (slotIdx u) = (gateSum g : ℝ) := by
        intro g hw c u
        rw [hX3_def, evalLayer_apply]; dsimp only [layer2]
        rw [hlargeChunk_some g hw c]; dsimp only; simp only [hmkStateVec_slot]
        rw [evalAttn_apply, Equiv.symm_apply_apply]
        let r := S.chunkPos g c
        let jMatch := S.chunkPos g ⟨0, S.hnumChunks_pos g⟩
        refine evalHead_retrieval_unique (p := p) (f := 0) (causal := false)
          ((layer2 ℓ).heads ⟨0, hH_pos⟩)
          X2 r jMatch ⟨0, by omega⟩ (by simp [attnMask_false_eq]) (gateSum g) s ?_ ?_
          (by simp only [pow_zero, mul_one]
              have : 2 ^ 3 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (show 3 ≤ p by omega)
              omega)
          (by simp only [pow_zero, mul_one]
              have h2p : 2 ^ p = 8 * 2 ^ B := by simp only [p, pow_add]; ring
              have := hgateSum_le g; have := hw_le_s g; omega)
        · refine ⟨?_, ?_⟩
          · dsimp only [layer2]
            rw [attnScore_mkConstKeyHead hH_pos hd_ge τ _ _ _ X2 r jMatch
              (hX2_bias r) (hX2_bias jMatch)]
            rw [hlargeChunk_some g hw c]
            exact binaryKey_inner_eq_zero τ _
          · dsimp only [layer2]
            rw [mulVec_V_mkConstKeyHead τ _ _ _ jMatch (X2 jMatch) ⟨0, by omega⟩]
            simp only [↓reduceIte]
            exact hX2_large g hw
        · intro t _ htne
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [layer2]
            rw [attnScore_mkConstKeyHead hH_pos hd_ge τ _ _ _ X2 r t (hX2_bias r) (hX2_bias t)]
            rw [hlargeChunk_some g hw c]
            have hne_bits : natBits B jMatch.val ≠ natBits B t.val := by
              intro heq
              exact htne (Fin.ext ((natBits_eq_iff (lt_trans jMatch.isLt hn_lt_B)
                (lt_trans t.isLt hn_lt_B)).mp heq).symm)
            have h1 := binaryKey_inner_le_neg hτ_nonneg hne_bits
            have h2 := hτ_ge s le_rfl
            linarith
          · dsimp only [layer2]
            rw [mulVec_V_mkConstKeyHead τ _ _ _ t (X2 t) ⟨0, by omega⟩]
            simp only [↓reduceIte]
            exact (hX2_slot0_bound t).1
          · dsimp only [layer2]
            rw [mulVec_V_mkConstKeyHead τ _ _ _ t (X2 t) ⟨0, by omega⟩]
            simp only [↓reduceIte]
            exact (hX2_slot0_bound t).2
      have hX3_small : ∀ (g : Fin m) (hw : w g ≤ H) (off : Fin (w g)),
          let u : Fin H := ⟨S.smallStart g + off.val, by
            have := S.hsmall_fit g hw; have hoff : off.val < C.fanIn ℓ g := off.isLt; omega⟩
          X3 (S.chunkPos g ⟨0, S.hnumChunks_pos g⟩) (slotIdx u) = (gateSum g : ℝ) := by
        intro g hw off u
        rw [hX3_def, evalLayer_apply]; dsimp only [layer2]
        rw [hlargeChunk_none_of_small g hw]; dsimp only; simp only [hmkStateVec_slot]
        rw [Finset.sum_eq_single g]
        · exact hX2_small g hw
        · intro g' hg' hne
          have hf := (Finset.mem_filter.mp hg').2
          have hlt' : u.val - S.smallStart g' < C.fanIn ℓ g' := by
            have h1 : S.smallStart g' ≤ u.val := hf.2.2.1
            have h2 : u.val < S.smallStart g' + C.fanIn ℓ g' := hf.2.2.2
            dsimp only [S] at h1 h2 ⊢; omega
          have hpos_eq : S.wirePos g' ⟨u.val - S.smallStart g', hlt'⟩ =
              S.wirePos g off := by
            rw [(S.hwirePos_small g' hf.1 _).1, (S.hwirePos_small g hw off).1, hf.2.1]
          have hslot_eq : S.wireSlot g' ⟨u.val - S.smallStart g', hlt'⟩ =
              S.wireSlot g off := by
            apply Fin.ext
            rw [(S.hwirePos_small g' hf.1 _).2, (S.hwirePos_small g hw off).2]
            have h1 : S.smallStart g' ≤ u.val := hf.2.2.1
            dsimp only [u, S] at h1 ⊢; omega
          exact absurd (S.hwire_inj _ _ _ _ hpos_eq hslot_eq).1 hne
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hw, rfl,
            by dsimp only [u, S]; omega,
            by dsimp only [u, S]; have hoff : off.val < C.fanIn ℓ g := off.isLt; omega⟩) hnot
      -- Helper: unique small gate owning `(r, u)` in Sublayers 3 & 4
      have hsmall_owner : ∀ (g : Fin m) (hw : w g ≤ H) (off : Fin (w g)),
          let r := S.chunkPos g ⟨0, S.hnumChunks_pos g⟩
          let u : Fin H := ⟨S.smallStart g + off.val, by
            have := S.hsmall_fit g hw; have hoff : off.val < C.fanIn ℓ g := off.isLt; omega⟩
          ∀ (hex : ∃ g' : Fin m, w g' ≤ H ∧ S.chunkPos g' ⟨0, S.hnumChunks_pos g'⟩ = r ∧
              S.smallStart g' ≤ u.val ∧ u.val < S.smallStart g' + w g'),
            hex.choose = g := by
        intro g hw off r u hex
        have hf := hex.choose_spec
        let g' := hex.choose
        have hlt' : u.val - S.smallStart g' < C.fanIn ℓ g' := by
          have h1 : S.smallStart g' ≤ u.val := hf.2.2.1
          have h2 : u.val < S.smallStart g' + C.fanIn ℓ g' := hf.2.2.2
          dsimp only [S] at h1 h2 ⊢
          omega
        have hpos_eq : S.wirePos g' ⟨u.val - S.smallStart g', hlt'⟩ = S.wirePos g off := by
          rw [(S.hwirePos_small g' hf.1 _).1, (S.hwirePos_small g hw off).1, hf.2.1]
        have hslot_eq : S.wireSlot g' ⟨u.val - S.smallStart g', hlt'⟩ = S.wireSlot g off := by
          apply Fin.ext
          rw [(S.hwirePos_small g' hf.1 _).2, (S.hwirePos_small g hw off).2]
          have h1 : S.smallStart g' ≤ u.val := hf.2.2.1
          dsimp only [u, S] at h1 ⊢; omega
        exact (S.hwire_inj _ _ _ _ hpos_eq hslot_eq).1
      -- **Sublayers 3 & 4**: 2-layer ReLU piecewise-linear indicator `1[S = t] * f_g(t)`.
      let tTargetVal (r : Fin n) (u : Fin H) : ℕ :=
        match largeChunkAt ℓ r with
        | some ⟨_, ch⟩ => ch.val * H + u.val + 1
        | none =>
          if hex : ∃ g : Fin (C.numGates ℓ), C.fanIn ℓ g ≤ H ∧
              (sched ℓ).chunkPos g ⟨0, (sched ℓ).hnumChunks_pos g⟩ = r ∧
              (sched ℓ).smallStart g ≤ u.val ∧ u.val < (sched ℓ).smallStart g + C.fanIn ℓ g then
            u.val - (sched ℓ).smallStart hex.choose + 1
          else 1
      have hne_pair : ∀ (u : Fin H) (c : Fin d), 1 ≤ c.val → finProdFinEquiv (u, c) ≠ biasIdx := by
        intro u c hc h
        rw [hbias_eq] at h
        have hv := congrArg (fun q : Fin H × Fin d ↦ q.2.val) (finProdFinEquiv.injective h)
        dsimp only at hv; omega
      have hX4_1 : ∀ (r : Fin n) (u : Fin H),
          X4 r (finProdFinEquiv (u, ⟨1, by omega⟩)) =
            max (X3 r (slotIdx u) - ((tTargetVal r u : ℝ) - 1)) 0 := by
        intro r u; rw [hX4_def, evalLayer_apply]; dsimp only [layer3, tTargetVal]
        simp only [hne_pair u ⟨1, by omega⟩ (by dsimp only; omega), ↓reduceIte,
          Equiv.symm_apply_apply]
      have hX4_2 : ∀ (r : Fin n) (u : Fin H),
          X4 r (finProdFinEquiv (u, ⟨2, by omega⟩)) =
            max (X3 r (slotIdx u) - (tTargetVal r u : ℝ)) 0 := by
        intro r u; rw [hX4_def, evalLayer_apply]; dsimp only [layer3, tTargetVal]
        simp only [hne_pair u ⟨2, by omega⟩ (by dsimp only; omega), ↓reduceIte,
          Equiv.symm_apply_apply, Nat.reduceEqDiff]
      have hX4_3 : ∀ (r : Fin n) (u : Fin H),
          X4 r (finProdFinEquiv (u, ⟨3, by omega⟩)) =
            max (X3 r (slotIdx u) - ((tTargetVal r u : ℝ) + 1)) 0 := by
        intro r u; rw [hX4_def, evalLayer_apply]; dsimp only [layer3, tTargetVal]
        simp only [hne_pair u ⟨3, by omega⟩ (by dsimp only; omega), ↓reduceIte,
          Equiv.symm_apply_apply, Nat.reduceEqDiff]
      have hX4_4 : ∀ (r : Fin n) (u : Fin H),
          X4 r (finProdFinEquiv (u, ⟨4, by omega⟩)) = max (X3 r (slotIdx u) + 1) 0 := by
        intro r u; rw [hX4_def, evalLayer_apply]; dsimp only [layer3]
        simp only [hne_pair u ⟨4, by omega⟩ (by dsimp only; omega), ↓reduceIte,
          Equiv.symm_apply_apply, Nat.reduceEqDiff]
      have hX4_5 : ∀ (r : Fin n) (u : Fin H),
          X4 r (finProdFinEquiv (u, ⟨5, by omega⟩)) = max (X3 r (slotIdx u)) 0 := by
        intro r u; rw [hX4_def, evalLayer_apply]; dsimp only [layer3]
        simp only [hne_pair u ⟨5, by omega⟩ (by dsimp only; omega), ↓reduceIte,
          Equiv.symm_apply_apply, Nat.reduceEqDiff]
      have hX4_6 : ∀ (r : Fin n) (u : Fin H),
          X4 r (finProdFinEquiv (u, ⟨6, by omega⟩)) = max (X3 r (slotIdx u) - 1) 0 := by
        intro r u; rw [hX4_def, evalLayer_apply]; dsimp only [layer3]
        simp only [hne_pair u ⟨6, by omega⟩ (by dsimp only; omega), ↓reduceIte,
          Equiv.symm_apply_apply, Nat.reduceEqDiff]
      -- Natural-number value of large chunk `(g, c)` after Sublayer 4 (`0` or `1`)
      let largeChunkInd (g : Fin m) (c : Fin (S.numChunks g)) : ℕ :=
        (if c.val = 0 ∧ gateSum g = 0 ∧ C.sym ℓ g 0 then 1 else 0) +
        ∑ u : Fin H,
          let t := c.val * H + u.val + 1
          if t ≤ w g ∧ gateSum g = t ∧ C.sym ℓ g t then 1 else 0
      have hlargeChunkInd_sum : ∀ (g : Fin m) (hw : H < w g),
          (∑ c : Fin (S.numChunks g), largeChunkInd g c) =
            if C.sym ℓ g (gateSum g) then 1 else 0 := by
        intro g hw
        dsimp only [largeChunkInd]
        rw [Finset.sum_add_distrib]
        have hzero_term : (∑ c : Fin (S.numChunks g),
            if c.val = 0 ∧ gateSum g = 0 ∧ C.sym ℓ g 0 then 1 else 0) =
            if gateSum g = 0 ∧ C.sym ℓ g 0 then 1 else 0 := by
          rw [Finset.sum_eq_single ⟨0, S.hnumChunks_pos g⟩]
          · simp
          · intro c _ hne; have : c.val ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hzero_term]
        by_cases hS0 : gateSum g = 0
        · simp only [hS0, true_and]
          have hpos_zero : (∑ c : Fin (S.numChunks g), ∑ u : Fin H,
              if c.val * H + u.val + 1 ≤ w g ∧ 0 = c.val * H + u.val + 1 ∧
                C.sym ℓ g (c.val * H + u.val + 1) then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun u _ ↦ by simp
          rw [hpos_zero, add_zero]
        · have hfirst0 : (if gateSum g = 0 ∧ C.sym ℓ g 0 then 1 else 0) = 0 := by simp [hS0]
          rw [hfirst0, zero_add]
          have hS_le : gateSum g ≤ w g := hgateSum_le g
          let e0 : Fin (w g) := ⟨gateSum g - 1, by omega⟩
          obtain ⟨hc0, _, _⟩ := S.hwirePos_large g hw e0
          let c0 : Fin (S.numChunks g) := ⟨e0.val / H, hc0⟩
          let u0 : Fin H := ⟨e0.val % H, Nat.mod_lt _ (by omega)⟩
          have ht0 : c0.val * H + u0.val + 1 = gateSum g := by
            have hdm := Nat.div_add_mod e0.val H
            rw [mul_comm] at hdm
            dsimp only [c0, u0, e0] at hdm ⊢; omega
          rw [Finset.sum_eq_single c0]
          · rw [Finset.sum_eq_single u0]
            · rw [ht0]; simp [hS_le]
            · intro u _ hune
              have hne_t : gateSum g ≠ c0.val * H + u.val + 1 := by
                intro heq; apply hune; apply Fin.ext
                have : c0.val * H + u.val + 1 = c0.val * H + u0.val + 1 := heq.symm.trans ht0.symm
                dsimp only [u0] at this; omega
              simp [hne_t]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro c _ hcne
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            have hne_t : gateSum g ≠ c.val * H + u.val + 1 := by
              intro heq; apply hcne; apply Fin.ext
              have h1 : c.val * H + u.val = e0.val := by dsimp only [e0]; omega
              have h2 : (c.val * H + u.val) / H = c.val := by
                rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt u.isLt, add_zero]
              rw [h1] at h2
              exact h2.symm
            simp [hne_t]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hX5_bias : ∀ t : Fin n, X5 t biasIdx = 1 := by
        intro t; rw [hX5_def, evalLayer_apply]; dsimp only [layer4]
        cases largeChunkAt ℓ t <;> simp only [hmkStateVec_bias]
      have hX5_large : ∀ (g : Fin m) (hw : H < w g) (c : Fin (S.numChunks g)),
          X5 (S.chunkPos g c) (slotIdx ⟨0, hH_pos⟩) = (largeChunkInd g c : ℝ) := by
        intro g hw c
        rw [hX5_def, evalLayer_apply]; dsimp only [layer4]
        rw [hlargeChunk_some g hw c]; dsimp only; simp only [hmkStateVec_slot]
        simp only [↓reduceIte, largeChunkInd, Nat.cast_add, Nat.cast_sum]
        congr 1
        · by_cases hc0 : c.val = 0
          · simp only [hc0, ↓reduceIte, true_and]
            rw [hX4_4, hX4_5, hX4_6, hX3_large g hw c ⟨0, hH_pos⟩]
            have h0 := piecewiseIndicator_eq (gateSum g) 0
            simp only [Nat.cast_zero, zero_sub, zero_add, sub_neg_eq_add, sub_zero] at h0
            rw [h0]
            by_cases hS0 : gateSum g = 0 <;> by_cases hsym : C.sym ℓ g 0 <;> simp [hS0, hsym]
          · simp [hc0]
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [hX4_1, hX4_2, hX4_3, hX3_large g hw c u]
          have ht_val : tTargetVal (S.chunkPos g c) u = c.val * H + u.val + 1 := by
            dsimp only [tTargetVal]; rw [hlargeChunk_some g hw c]
          rw [ht_val, piecewiseIndicator_eq (gateSum g) (c.val * H + u.val + 1)]
          by_cases hle : c.val * H + u.val + 1 ≤ C.fanIn ℓ g <;>
            by_cases heq : gateSum g = c.val * H + u.val + 1 <;>
            by_cases hsym : C.sym ℓ g (c.val * H + u.val + 1) <;>
            simp [hle, heq, hsym, w]
      have hX5_small : ∀ (g : Fin m) (hw : w g ≤ H) (off : Fin (w g)),
          let u : Fin H := ⟨S.smallStart g + off.val, by
            have := S.hsmall_fit g hw; have hoff : off.val < C.fanIn ℓ g := off.isLt; omega⟩
          X5 (S.chunkPos g ⟨0, S.hnumChunks_pos g⟩) (slotIdx u) =
            (if off.val = 0 ∧ gateSum g = 0 ∧ C.sym ℓ g 0 then (1 : ℝ) else 0) +
            (if gateSum g = off.val + 1 ∧ C.sym ℓ g (off.val + 1) then 1 else 0) := by
        intro g hw off u
        rw [hX5_def, evalLayer_apply]; dsimp only [layer4]
        rw [hlargeChunk_none_of_small g hw]; dsimp only; simp only [hmkStateVec_slot]
        have hex : ∃ g' : Fin m, w g' ≤ H ∧
            S.chunkPos g' ⟨0, S.hnumChunks_pos g'⟩ = S.chunkPos g ⟨0, S.hnumChunks_pos g⟩ ∧
            S.smallStart g' ≤ u.val ∧ u.val < S.smallStart g' + w g' :=
          ⟨g, hw, rfl, by dsimp only [u]; omega, by dsimp only [u]; have := off.isLt; omega⟩
        have hown : hex.choose = g := hsmall_owner g hw off hex
        have hex' : ∃ g' : Fin (C.numGates ℓ), C.fanIn ℓ g' ≤ H ∧
            (sched ℓ).chunkPos g' ⟨0, (sched ℓ).hnumChunks_pos g'⟩ =
              S.chunkPos g ⟨0, S.hnumChunks_pos g⟩ ∧
            (sched ℓ).smallStart g' ≤ u.val ∧ u.val < (sched ℓ).smallStart g' + C.fanIn ℓ g' := hex
        have hown' : hex'.choose = g := hown
        have ht_val : tTargetVal (S.chunkPos g ⟨0, S.hnumChunks_pos g⟩) u = off.val + 1 := by
          dsimp only [tTargetVal]
          rw [hlargeChunk_none_of_small g hw]
          simp only [hex', ↓reduceDIte, hown']
          dsimp only [u, S]; omega
        have ht_eq' : u.val - (sched ℓ).smallStart hex'.choose + 1 = off.val + 1 := by
          rw [hown']; dsimp only [u, S]; omega
        simp only [hex', ↓reduceDIte]
        rw [hX4_1, hX4_2, hX4_3, hX4_4, hX4_5, hX4_6, ht_val, ht_eq', hown', hX3_small g hw off]
        have h0 := piecewiseIndicator_eq (gateSum g) 0
        simp only [Nat.cast_zero, zero_sub, zero_add, sub_neg_eq_add, sub_zero] at h0
        rw [h0, piecewiseIndicator_eq (gateSum g) (off.val + 1)]
        congr 1
        · by_cases ho0 : off.val = 0 <;> by_cases hS0 : gateSum g = 0 <;>
            by_cases hsym : C.sym ℓ g 0 <;> simp [ho0, hS0, hsym]
        · by_cases heq : gateSum g = off.val + 1 <;>
            by_cases hsym : C.sym ℓ g (off.val + 1) <;> simp [heq, hsym]
      have hX5_slot0_bound : ∀ t : Fin n, 0 ≤ X5 t (slotIdx ⟨0, hH_pos⟩) ∧
          X5 t (slotIdx ⟨0, hH_pos⟩) ≤ (s : ℝ) := by
        intro t
        by_cases hlg : ∃ (g : Fin m) (_ : H < w g) (c : Fin (S.numChunks g)), S.chunkPos g c = t
        · obtain ⟨g, hw, c, rfl⟩ := hlg
          rw [hX5_large g hw c]
          refine ⟨Nat.cast_nonneg _, ?_⟩
          have hle1 : largeChunkInd g c ≤ 1 := by
            have := Finset.single_le_sum (f := largeChunkInd g) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ c)
            rw [hlargeChunkInd_sum g hw] at this
            split_ifs at this <;> omega
          have h1s : 1 ≤ s := le_trans (C.hfanIn ℓ g) (hw_le_s g)
          exact_mod_cast le_trans hle1 h1s
        · by_cases hex : ∃ g : Fin m, w g ≤ H ∧
              S.chunkPos g ⟨0, S.hnumChunks_pos g⟩ = t ∧
              S.smallStart g ≤ 0 ∧ 0 < S.smallStart g + w g
          · obtain ⟨g, hw, rfl, hs0, _⟩ := hex
            have hval := hX5_small g hw ⟨0, C.hfanIn ℓ g⟩
            have hu0 : (⟨S.smallStart g + 0, by
                have := S.hsmall_fit g hw; have := C.hfanIn ℓ g; omega⟩ : Fin H) =
                ⟨0, hH_pos⟩ := by
              apply Fin.ext; dsimp only; omega
            rw [hu0] at hval
            rw [hval]
            have h1s : 1 ≤ s := le_trans (C.hfanIn ℓ g) (hw_le_s g)
            by_cases h2 : gateSum g = 0
            · by_cases h3 : C.sym ℓ g 0 <;> simp [h2, h3, h1s]
            · by_cases h4 : gateSum g = 1
              · by_cases h5 : C.sym ℓ g 1 <;> simp [h4, h5, h1s]
              · simp [h2, h4]
          · rw [hX5_def, evalLayer_apply]; dsimp only [layer4]
            rw [hlargeChunk_none_of_not t hlg]; dsimp only; simp only [hmkStateVec_slot]
            have hno : ¬ ∃ g : Fin (C.numGates ℓ), C.fanIn ℓ g ≤ H ∧
                (sched ℓ).chunkPos g ⟨0, (sched ℓ).hnumChunks_pos g⟩ = t ∧
                (sched ℓ).smallStart g ≤ (⟨0, hH_pos⟩ : Fin H).val ∧
                (⟨0, hH_pos⟩ : Fin H).val < (sched ℓ).smallStart g + C.fanIn ℓ g := hex
            simp only [hno, ↓reduceDIte]
            exact ⟨le_rfl, Nat.cast_nonneg s⟩
      -- **Sublayer 5 (`X6`)**: Gather large-gate indicator chunks via `evalHead_retrieval_avg`,
      -- and sum small-gate indicator slots, yielding exact `C.evalLayer x (k + 1)`.
      have hX6_bias : ∀ t : Fin n, X6 t biasIdx = 1 := by
        intro t; rw [hX6_def, evalLayer_apply]; dsimp only [layer5]
        cases largeChunkAt ℓ t with
        | none => simp only [hmkStateVec_bias]
        | some q =>
          dsimp only
          split_ifs <;> simp only [hmkStateVec_bias]
      have hX6_large : ∀ (g : Fin m) (hw : H < w g),
          X6 (S.chunkPos g ⟨0, S.hnumChunks_pos g⟩) (slotIdx ⟨0, hH_pos⟩) =
            if C.sym ℓ g (gateSum g) then 1 else 0 := by
        intro g hw
        rw [hX6_def, evalLayer_apply]; dsimp only [layer5]
        rw [hlargeChunk_some g hw ⟨0, S.hnumChunks_pos g⟩]
        simp only [↓reduceIte, hmkStateVec_slot]
        rw [evalAttn_apply, Equiv.symm_apply_apply]
        let r := S.chunkPos g ⟨0, S.hnumChunks_pos g⟩
        let M : Finset (Fin n) := Finset.univ.image (S.chunkPos g)
        have hM_inj : Function.Injective (S.chunkPos g) := fun c₁ c₂ h ↦
          Fin.ext (S.hlarge_inj g hw c₁ g hw c₂ h).2
        have hM_card : M.card = S.numChunks g := by
          rw [Finset.card_image_of_injective _ hM_inj, Finset.card_univ, Fintype.card_fin]
        have hM_card_le_n : M.card ≤ n :=
          le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
        let vFn (t : Fin n) : ℕ :=
          if ht : ∃ c : Fin (S.numChunks g), S.chunkPos g c = t then
            largeChunkInd g ht.choose else 0
        have hvFn_eq : ∀ c : Fin (S.numChunks g), vFn (S.chunkPos g c) = largeChunkInd g c := by
          intro c
          have hex : ∃ c' : Fin (S.numChunks g), S.chunkPos g c' = S.chunkPos g c := ⟨c, rfl⟩
          simp only [vFn, hex, ↓reduceDIte]
          rw [hM_inj hex.choose_spec]
        have hsum_v : ∑ t ∈ M, vFn t = if C.sym ℓ g (gateSum g) then 1 else 0 := by
          rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ hM_inj h)]
          simp_rw [hvFn_eq]
          exact hlargeChunkInd_sum g hw
        have havg := evalHead_retrieval_avg (p := p) (f := 0) (causal := false)
          ((layer5 ℓ).heads ⟨0, hH_pos⟩)
          X5 r ⟨0, by omega⟩ M (by simp [attnMask_false_eq]) vFn s ?_ ?_
          (by simp only [pow_zero, mul_one]
              have h2p : 2 ^ p = 8 * 2 ^ B := by simp only [p, pow_add]; ring
              omega)
          (by simp only [pow_zero, mul_one, hsum_v]
              have h2p : 2 ^ p = 8 * 2 ^ B := by simp only [p, pow_add]; ring
              split_ifs <;> omega)
        · rw [havg, ← Nat.cast_sum, hsum_v, hM_card]
          have hpos : (S.numChunks g : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (S.hnumChunks_pos g))
          cases C.sym ℓ g (gateSum g)
          · simp
          · simpa using div_mul_cancel₀ (1 : ℝ) hpos
        · intro t ht
          rw [Finset.mem_image] at ht
          obtain ⟨c, _, rfl⟩ := ht
          refine ⟨?_, ?_⟩
          · dsimp only [layer5]
            rw [attnScore_mkConstKeyHead hH_pos hd_ge τ _ _ _ X5 r (S.chunkPos g c)
              (hX5_bias r) (hX5_bias _)]
            rw [hlargeChunk_some g hw ⟨0, S.hnumChunks_pos g⟩, hlargeChunk_some g hw c]
            exact binaryKey_inner_eq_zero τ _
          · dsimp only [layer5]
            rw [mulVec_V_mkConstKeyHead τ _ _ _ (S.chunkPos g c) (X5 _) ⟨0, by omega⟩]
            simp only [↓reduceIte, hvFn_eq c]
            exact hX5_large g hw c
        · intro t _ htM
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [layer5]
            rw [attnScore_mkConstKeyHead hH_pos hd_ge τ _ _ _ X5 r t (hX5_bias r) (hX5_bias t)]
            rw [hlargeChunk_some g hw ⟨0, S.hnumChunks_pos g⟩]
            have hne_key : natBits B g.val ≠
                (match largeChunkAt ℓ t with
                | some ⟨g', _⟩ => natBits B g'.val
                | none => natBits B (m + 1)) := by
              by_cases hlg : ∃ (g' : Fin m) (_ : H < w g') (c' : Fin (S.numChunks g')),
                  S.chunkPos g' c' = t
              · obtain ⟨g', hw', c', rfl⟩ := hlg
                rw [hlargeChunk_some g' hw' c']
                intro heqb
                have hgeq : g = g' := Fin.ext ((natBits_eq_iff (lt_trans g.isLt (by omega))
                  (lt_trans g'.isLt (by omega))).mp heqb)
                subst hgeq
                exact htM (Finset.mem_image.mpr ⟨c', Finset.mem_univ _, rfl⟩)
              · rw [hlargeChunk_none_of_not t hlg]
                intro heqb
                have := (natBits_eq_iff (lt_trans g.isLt (by omega)) hnumGates_lt_B).mp heqb
                have := g.isLt; omega
            have h1 := binaryKey_inner_le_neg hτ_nonneg hne_key
            have h2 := hτ_ge s le_rfl
            linarith
          · dsimp only [layer5]
            rw [mulVec_V_mkConstKeyHead τ _ _ _ t (X5 t) ⟨0, by omega⟩]
            simp only [↓reduceIte]; exact (hX5_slot0_bound t).1
          · dsimp only [layer5]
            rw [mulVec_V_mkConstKeyHead τ _ _ _ t (X5 t) ⟨0, by omega⟩]
            simp only [↓reduceIte]; exact (hX5_slot0_bound t).2
      have hX6_small : ∀ (g : Fin m) (hw : w g ≤ H),
          X6 (S.chunkPos g ⟨0, S.hnumChunks_pos g⟩) (slotIdx (S.outSlot g)) =
            if C.sym ℓ g (gateSum g) then 1 else 0 := by
        intro g hw
        rw [hX6_def, evalLayer_apply]; dsimp only [layer5]
        rw [hlargeChunk_none_of_small g hw]; dsimp only; simp only [hmkStateVec_slot]
        rw [Finset.sum_eq_single g]
        · have hw' : C.fanIn ℓ g ≤ H := hw
          simp only [hw', ↓reduceDIte]
          have hsum_eq :
              (∑ off : Fin (C.fanIn ℓ g),
                X5 (S.chunkPos g ⟨0, S.hnumChunks_pos g⟩)
                  (slotIdx ⟨(sched ℓ).smallStart g + off.val, by
                    have := (sched ℓ).hsmall_fit g hw'; have := off.isLt; omega⟩)) =
              ∑ off : Fin (w g),
                ((if off.val = 0 ∧ gateSum g = 0 ∧ C.sym ℓ g 0 then (1 : ℝ) else 0) +
                 (if gateSum g = off.val + 1 ∧ C.sym ℓ g (off.val + 1) then 1 else 0)) :=
            Finset.sum_congr rfl fun off _ ↦ hX5_small g hw off
          rw [hsum_eq, Finset.sum_add_distrib]
          have h0_sum : (∑ off : Fin (w g),
              if off.val = 0 ∧ gateSum g = 0 ∧ C.sym ℓ g 0 then (1 : ℝ) else 0) =
              if gateSum g = 0 ∧ C.sym ℓ g 0 then 1 else 0 := by
            rw [Finset.sum_eq_single ⟨0, C.hfanIn ℓ g⟩]
            · simp
            · intro off _ hne; have : off.val ≠ 0 := fun h ↦ hne (Fin.ext h); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h0_sum]
          by_cases hS0 : gateSum g = 0
          · simp only [hS0, true_and]
            have hrest : (∑ off : Fin (w g),
                if 0 = off.val + 1 ∧ C.sym ℓ g (off.val + 1) then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun off _ ↦ by simp
            rw [hrest, add_zero]
          · simp only [hS0, false_and, ↓reduceIte, zero_add]
            have hS_le : gateSum g ≤ w g := hgateSum_le g
            rw [Finset.sum_eq_single ⟨gateSum g - 1, by omega⟩]
            · simp [show gateSum g - 1 + 1 = gateSum g by omega]
            · intro off _ hne
              have : gateSum g ≠ off.val + 1 := fun h ↦ hne (Fin.ext (by dsimp only; omega))
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
        · intro g' hg' hne
          have hf := (Finset.mem_filter.mp hg').2
          exact absurd (S.hout_inj g' g hf.2.1 hf.2.2) hne
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hw, rfl, rfl⟩) hnot
      -- Conclude all 3 parts of the inductive invariant at `k + 1`.
      change (∀ t : Fin n, X6 t biasIdx = 1) ∧
        (∀ (t : Fin n) (u : Fin H), ∃ b : ℕ, b ≤ 1 ∧ X6 t (slotIdx u) = (b : ℝ)) ∧
        (∀ g : Fin (C.layerWidth (k + 1)),
          X6 (levelPos (k + 1) g) (slotIdx (levelSlot (k + 1) g)) =
            if C.evalLayer x (k + 1) g then 1 else 0)
      refine ⟨hX6_bias, fun t u ↦ ?_, fun g ↦ ?_⟩
      · by_cases hlg : ∃ (g : Fin m) (_ : H < w g) (c : Fin (S.numChunks g)), S.chunkPos g c = t
        · obtain ⟨g, hw, c, rfl⟩ := hlg
          by_cases hc0 : c.val = 0
          · have hc_eq : c = ⟨0, S.hnumChunks_pos g⟩ := Fin.ext hc0; subst hc_eq
            by_cases hu0 : u.val = 0
            · have hu_eq : u = ⟨0, hH_pos⟩ := Fin.ext hu0; subst hu_eq
              simp_rw [hX6_large g hw]
              cases C.sym ℓ g (gateSum g)
              · exact ⟨0, by omega, by simp⟩
              · exact ⟨1, by omega, by simp⟩
            · refine ⟨0, by omega, ?_⟩
              rw [hX6_def, evalLayer_apply]; dsimp only [layer5]
              rw [hlargeChunk_some g hw ⟨0, S.hnumChunks_pos g⟩]
              simp only [↓reduceIte, hmkStateVec_slot, hu0, Nat.cast_zero]
          · refine ⟨0, by omega, ?_⟩
            rw [hX6_def, evalLayer_apply]; dsimp only [layer5]
            rw [hlargeChunk_some g hw c]
            simp only [hc0, ↓reduceIte, hmkStateVec_slot, Nat.cast_zero]
        · by_cases hsm : ∃ g : Fin m, w g ≤ H ∧
              S.chunkPos g ⟨0, S.hnumChunks_pos g⟩ = t ∧ S.outSlot g = u
          · obtain ⟨g, hw, rfl, rfl⟩ := hsm
            simp_rw [hX6_small g hw]
            cases C.sym ℓ g (gateSum g)
            · exact ⟨0, by omega, by simp⟩
            · exact ⟨1, by omega, by simp⟩
          · refine ⟨0, by omega, ?_⟩
            rw [hX6_def, evalLayer_apply]; dsimp only [layer5]
            rw [hlargeChunk_none_of_not t hlg]; dsimp only; simp only [hmkStateVec_slot]
            have hempty : Finset.univ.filter (fun g : Fin m ↦
                w g ≤ H ∧ S.chunkPos g ⟨0, S.hnumChunks_pos g⟩ = t ∧ S.outSlot g = u) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro g _ h; exact hsm ⟨g, h⟩
            rw [hempty, Finset.sum_empty, Nat.cast_zero]
      · let g' : Fin m := Fin.cast (C.layerWidth_succ_of_le hkL) g
        have hpos_eq : levelPos (k + 1) g = S.chunkPos g' ⟨0, S.hnumChunks_pos g'⟩ := by
          simp [levelPos, hkL, S, g', ℓ]
        have hslot_eq : levelSlot (k + 1) g = S.outSlot g' := by
          simp [levelSlot, hkL, S, g', ℓ]
        have heval_eq : C.evalLayer x (k + 1) g = C.sym ℓ g' (gateSum g') := by
          rw [C.evalLayer_succ_of_lt x hk_lt g]
        rw [hpos_eq, hslot_eq, heval_eq]
        by_cases hw : w g' ≤ H
        · exact hX6_small g' hw
        · have hgt : H < w g' := by omega
          have hout0 : S.outSlot g' = ⟨0, hH_pos⟩ := Fin.ext (S.hout_large g' hgt)
          rw [hout0]
          exact hX6_large g' hgt
  -- Finally, evaluate at `k = L` and gate `0` of layer `L - 1`, which lives at token position `0`.
  obtain ⟨_, _, hfinal⟩ := hinv_layer L le_rfl
  let gOut : Fin (C.layerWidth L) := ⟨0, by
    rw [C.layerWidth_of_pos_le (by omega) le_rfl]
    exact C.hnumGates ⟨L - 1, by omega⟩⟩
  have hpos0 : levelPos L gOut = ⟨0, by omega⟩ := by
    dsimp only [levelPos, gOut]
    have hL0 : L ≠ 0 := by omega
    simp only [hL0, le_rfl, ↓reduceDIte]
    have hsched_last : sched ⟨L - 1, by omega⟩ =
        (rawSched ⟨L - 1, by omega⟩).permutePos
          (Equiv.swap ⟨0, by omega⟩
            ((rawSched ⟨L - 1, by omega⟩).chunkPos ⟨0, C.hnumGates ⟨L - 1, by omega⟩⟩
              ⟨0, (rawSched ⟨L - 1, by omega⟩).hnumChunks_pos _⟩)) := by
      dsimp only [sched]
      split_ifs with hlast
      · rfl
      · exact absurd rfl hlast
    rw [hsched_last]
    have hcast0 : (Fin.cast (C.layerWidth_of_pos_le hL0 le_rfl) gOut :
        Fin (C.numGates ⟨L - 1, by omega⟩)) = ⟨0, C.hnumGates ⟨L - 1, by omega⟩⟩ :=
      Fin.ext rfl
    rw [hcast0]
    exact (LayerSchedule.permutePos_chunkPos _ _ _ _).trans (Equiv.swap_apply_right _ _)
  have hslot_fin : levelSlot L gOut = outSlotFinal := by
    dsimp only [levelSlot, gOut, outSlotFinal, lastGate0]
    have hL0 : L ≠ 0 := by omega
    simp only [hL0, ↓reduceDIte, le_rfl]
    rfl
  have hv := hfinal gOut
  rw [hpos0, hslot_fin] at hv
  rw [evalEncoder_eq]
  change decide (1 / 2 ≤ X (6 * L) le_rfl ⟨0, by omega⟩ (slotIdx outSlotFinal)) = C.eval hL x
  rw [hv]
  change decide (1 / 2 ≤ if C.eval hL x then (1 : ℝ) else 0) = C.eval hL x
  cases C.eval hL x <;> norm_num

/-- **Appendix B (Contrapositive Lower-Bound Transfer)**:
If a Boolean function `f : (Fin n → Bool) → Bool` (`n ≥ 2`) cannot be computed by any
`(6 * L)`-layer non-uniform encoder-only Transformer with `H = 5 * s / n + 1` heads, head dimension
`d = 2 * Nat.clog 2 (n + s + 2) + H + 4`, and precision `p = Nat.clog 2 (n + s + 2) + 3`, then
no depth-`L` (`L > 0`) layered symmetric Boolean circuit with at most `s` wires computes `f`. -/
theorem encoder_lb_implies_sym_circuit_lb {n L s : ℕ} (hn : 2 ≤ n) (hL : 0 < L)
    (f : (Fin n → Bool) → Bool)
    (hEncLB : ∀ s' ≤ s,
      let H := 5 * s' / n + 1
      let B := Nat.clog 2 (n + s' + 2)
      let d := 2 * B + H + 4
      let p := B + 3
      ∀ (T : NonUniformTransformer n (6 * L) H d p 0)
        (emb : Fin n → Bool → Fin (H * d) → ℝ)
        (readout : (Fin (H * d) → ℝ) → Bool),
        ∃ x : Fin n → Bool, readout (T.evalEncoder (fun i ↦ emb i (x i)) ⟨0, by omega⟩) ≠ f x) :
    ∀ C : LayeredSymCircuit n L, C.wireCount ≤ s → ∃ x : Fin n → Bool, C.eval hL x ≠ f x := by
  intro C hCw
  obtain ⟨T, emb, readout, hsol⟩ := encoder_simulates_symmetric_circuit hn hL C
  obtain ⟨x, hx⟩ := hEncLB C.wireCount hCw T emb readout
  exact ⟨x, fun h ↦ hx ((hsol x).trans h)⟩

end Papers.arxiv_2412_02975
end
