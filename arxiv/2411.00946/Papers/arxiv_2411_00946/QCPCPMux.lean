module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.QCPCPPolynomial

import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Multiplexed Variable-Length Verifier Circuit

Provides `muxVerifier`, which runs `qn L + 1` disjoint copies of a proof-free
`UniformDualOracleCircuit` `V` at input lengths `baseLen L, baseLen L + 1, …, baseLen L + qn L`
and uses a one-hot classical selector register to Toffoli-multiplex the unique active verifier's
acceptance bit onto the final output qubit.

## Main definitions

* `Papers.arxiv_2411_00946.muxVerifier`: multiplexed variable-length verifier circuit family.

## Main results

* `Papers.arxiv_2411_00946.measureProb_eval_mapWires_disjoint`: any unitary circuit on a wire
  block disjoint from `outW` preserves the measurement probability of qubit `outW`.
* `Papers.arxiv_2411_00946.acceptProb_muxVerifier`: exact acceptance probability on one-hot
  packed inputs.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-- Any circuit acting only on wires in an embedding `emb` disjoint from `outW` preserves the
measurement probability of qubit `outW`. -/
theorem measureProb_eval_mapWires_disjoint {w W : ℕ} (emb : Fin w ↪ Fin W)
    (outW : Fin W) (hdisj : ∀ i, emb i ≠ outW) (C : Circuit w) (φ : Qubits W) :
    measureProb (Circuit.eval (Circuit.mapWires emb C) φ)
        (Finset.univ.filter fun z : Fin W → Bool => z outW = true) =
      measureProb φ (Finset.univ.filter fun z : Fin W → Bool => z outW = true) := by
  classical
  let Base : Finset (Fin W → Bool) :=
    Finset.univ.filter fun u : Fin W → Bool => ∀ i : Fin w, u (emb i) = false
  let projBase (Z : Fin W → Bool) : Fin W → Bool :=
    fun j => if ∃ i, emb i = j then false else Z j
  have hproj_mem (Z : Fin W → Bool) : projBase Z ∈ Base := by
    simp only [Base, mem_filter, mem_univ, true_and, projBase]
    intro i; rw [ite_eq_left ⟨i, rfl⟩]
  have hproj_agree (Z : Fin W → Bool) : AgreeOff emb Z (projBase Z) := by
    intro j hj
    have hnot : ¬ ∃ i, emb i = j := by rintro ⟨i, hi⟩; exact hj i hi
    simp only [projBase, ite_eq_right hnot]
  have hproj_glue (Z : Fin W → Bool) : glue emb (Z ∘ emb) (projBase Z) = Z :=
    glue_comp_of_agreeOff (hproj_agree Z)
  have hagree_iff (Z : Fin W → Bool) {u : Fin W → Bool} (hu : u ∈ Base) :
      AgreeOff emb Z u ↔ u = projBase Z := by
    constructor
    · intro ha; funext j
      by_cases hj : ∃ i, emb i = j
      · obtain ⟨i, rfl⟩ := hj
        have hex : ∃ i', emb i' = emb i := ⟨i, rfl⟩
        simp only [projBase, ite_eq_left hex]
        exact (mem_filter.mp hu).2 i
      · simp only [projBase, ite_eq_right hj]
        exact (ha j fun i hi => hj ⟨i, hi⟩).symm
    · rintro rfl; exact hproj_agree Z
  let fiber (u : Fin W → Bool) : Qubits w := WithLp.toLp 2 fun a => φ.ofLp (glue emb a u)
  have hdecomp : φ = ∑ u ∈ Base, embedState emb u (fiber u) := by
    ext Z
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [sum_eq_single (projBase Z)]
    · rw [embedState_apply, ite_eq_left (hproj_agree Z)]
      simp only [fiber, hproj_glue]
    · intro u hu hne
      rw [embedState_apply, ite_eq_right (fun ha => hne ((hagree_iff Z hu).mp ha))]
    · exact fun h => absurd (hproj_mem Z) h
  have hdecomp_eval : Circuit.eval (Circuit.mapWires emb C) φ =
      ∑ u ∈ Base, embedState emb u (Circuit.eval C (fiber u)) := by
    conv_lhs => rw [hdecomp, map_sum]
    refine sum_congr rfl fun u _ => Circuit.eval_mapWires_embedState C emb u (fiber u)
  have hmp_decomp (f : (Fin W → Bool) → Qubits w) :
      measureProb (∑ u ∈ Base, embedState emb u (f u))
          (Finset.univ.filter fun Z : Fin W → Bool => Z outW = true) =
        ∑ u ∈ Base with u outW = true, ‖f u‖ ^ 2 := by
    rw [measureProb]
    have hamp (Z : Fin W → Bool) :
        (∑ u ∈ Base, embedState emb u (f u)).ofLp Z = (f (projBase Z)).ofLp (Z ∘ emb) := by
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      rw [sum_eq_single (projBase Z)]
      · rw [embedState_apply, ite_eq_left (hproj_agree Z)]
      · intro u hu hne
        rw [embedState_apply, ite_eq_right (fun ha => hne ((hagree_iff Z hu).mp ha))]
      · exact fun h => absurd (hproj_mem Z) h
    simp_rw [hamp]
    have hbij : ∑ Z ∈ Finset.univ.filter (fun Z : Fin W → Bool => Z outW = true),
          ‖(f (projBase Z)).ofLp (Z ∘ emb)‖ ^ 2 =
        ∑ p ∈ (Base.filter fun u => u outW = true) ×ˢ (Finset.univ : Finset (Fin w → Bool)),
          ‖(f p.1).ofLp p.2‖ ^ 2 := by
      refine Finset.sum_bij (fun Z _ => (projBase Z, Z ∘ emb)) ?_ ?_ ?_ ?_
      · intro Z hZ
        refine mem_product.mpr ⟨mem_filter.mpr ⟨hproj_mem Z, ?_⟩, mem_univ _⟩
        have hnot : ¬ ∃ i, emb i = outW := by rintro ⟨i, hi⟩; exact hdisj i hi
        simp only [projBase, ite_eq_right hnot]
        exact (mem_filter.mp hZ).2
      · intro Z₁ _ Z₂ _ h
        have h1 : projBase Z₁ = projBase Z₂ := congrArg Prod.fst h
        have h2 : Z₁ ∘ emb = Z₂ ∘ emb := congrArg Prod.snd h
        rw [← hproj_glue Z₁, ← hproj_glue Z₂, h1, h2]
      · intro ⟨u, a⟩ hp
        have hu : u ∈ Base := (mem_filter.mp (mem_product.mp hp).1).1
        have hout : u outW = true := (mem_filter.mp (mem_product.mp hp).1).2
        refine ⟨glue emb a u, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [glue_of_not emb a u hdisj, hout]
        · refine Prod.ext ?_ (glue_comp emb a u)
          exact ((hagree_iff (glue emb a u) hu).mp (agreeOff_glue emb a u)).symm
      · intro _ _; rfl
    rw [hbij, sum_product]
    refine sum_congr rfl fun u _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
  rw [hdecomp_eval, hmp_decomp, hdecomp, hmp_decomp]
  refine sum_congr rfl fun u _ => ?_
  rw [Circuit.norm_eval]

/-- Uniform maximum width over the `qn L + 1` verifier instances at lengths
`baseLen L + 0, …, baseLen L + qn L`. -/
private def muxWMax (V : UniformDualOracleCircuit) (baseLen qn : ℕ → ℕ) (L : ℕ) : ℕ :=
  ((List.range (qn L + 1)).map fun k => V.width (baseLen L + k)).foldl max 0

private theorem le_muxWMax (V : UniformDualOracleCircuit) (baseLen qn : ℕ → ℕ)
    (L k : ℕ) (hk : k < qn L + 1) : V.width (baseLen L + k) ≤ muxWMax V baseLen qn L := by
  have haux : ∀ (l : List ℕ) (a init : ℕ), a ∈ l → a ≤ l.foldl max init := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons b l ih =>
      intro a init ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · refine (le_max_right init a).trans ?_
        have hge : ∀ (l' : List ℕ) (x : ℕ), x ≤ l'.foldl max x := by
          intro l'; induction l' with
          | nil => intro _; exact le_rfl
          | cons c l' ih' => intro x; exact (le_max_left x c).trans (ih' _)
        exact hge l (max init a)
      · exact ih a (max init b) hmem
  exact haux _ _ 0 (List.mem_map_of_mem (List.mem_range.mpr hk))

private theorem computableInPolyTime_muxWMax (V : UniformDualOracleCircuit)
    {baseLen qn : ℕ → ℕ}
    (hbase : ComputableInPolyTime baseLen encUnary encUnary)
    (hqn : ComputableInPolyTime qn encUnary encUnary) :
    ComputableInPolyTime (muxWMax V baseLen qn) encUnary encUnary := by
  unfold muxWMax
  have hlist : ComputableInPolyTime
      (fun L => (List.range (qn L + 1)).map fun k => V.width (baseLen L + k))
      encUnary (encList encUnary) :=
    ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hqn (.const 1)))
      (V.computableInPolyTime_width.comp
        (ComputableInPolyTime.unary_add' (hbase.comp (.fst _ _)) (.snd _ _)))
  obtain ⟨c, d, hbound⟩ := V.computableInPolyTime_width.polyBounded_length.exists_le
  obtain ⟨cB, dB, hBnd⟩ :=
    (ComputableInPolyTime.unary_add' hbase hqn).polyBounded_length.exists_le
  let B (L : ℕ) : ℕ := c * (cB * (L + 1) ^ dB + 2) ^ d
  have hB_pb : PolyBounded (fun L : ℕ => (encUnary L).length) B :=
    (ComputableInPolyTime.unary_mul' (.const c)
      ((ComputableInPolyTime.unary_pow d).comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (.const cB)
            ((ComputableInPolyTime.unary_pow dB).comp
              (ComputableInPolyTime.unary_add' .id' (.const 1))))
          (.const 2)))).polyBounded
  refine ComputableInPolyTime.foldl' (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (step := max) hlist (.const 0) ComputableInPolyTime.unary_max hB_pb
    fun L i _ => ?_
  have hstep : ∀ (l : List ℕ) (init : ℕ), init ≤ B L → (∀ x ∈ l, x ≤ B L) →
      l.foldl max init ≤ B L := by
    intro l; induction l with
    | nil => intro init hi _; exact hi
    | cons a l ih =>
      intro init hi hl
      exact ih (max init a) (max_le hi (hl a (List.mem_cons_self ..)))
        fun x hx => hl x (List.mem_cons_of_mem _ hx)
  simp only [encUnary_apply, List.length_replicate]
  refine hstep _ 0 (Nat.zero_le _) fun x hx => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hx)
  have hk' := List.mem_range.mp hk
  have hb1 := hbound (baseLen L + k)
  have hb2 := hBnd L
  simp only [encUnary_apply, List.length_replicate] at hb1 hb2
  have harg : baseLen L + k + 1 ≤ cB * (L + 1) ^ dB + 2 := by omega
  exact hb1.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left harg d))

/-- Gate list for block `k` of `muxVerifier`: copy `baseLen L + k` input bits, run `V`, and
Toffoli-multiplex the block's acceptance bit onto `finalOut` controlled on selector bit `k`. -/
private def muxBlockGates (V : UniformDualOracleCircuit) (baseLen maxVerLen qn : ℕ → ℕ)
    (L k : ℕ) : List DualOracleGateCode :=
  let wm := muxWMax V baseLen qn L
  let bStart := L + k * wm
  let finalOut := L + (qn L + 1) * wm
  (copyBlockCodes 0 bStart (baseLen L + k)).map .elem ++
    (V.gates (baseLen L + k)).map (DualOracleGateCode.shift bStart) ++
    [.elem (false, finalOut, [maxVerLen L + k, bStart + V.outStart (baseLen L + k)])]

/-- Multiplexed variable-length verifier circuit family running `qn L + 1` disjoint copies of `V`
at input lengths `baseLen L + k` and selecting the output with one-hot selector bits at
`[maxVerLen L, maxVerLen L + qn L]`. -/
def muxVerifier (V : UniformDualOracleCircuit) (hVout : ∀ n, 0 < V.outLen n)
    (baseLen maxVerLen qn : ℕ → ℕ)
    (hbase : ComputableInPolyTime baseLen encUnary encUnary)
    (hmax : ComputableInPolyTime maxVerLen encUnary encUnary)
    (hqn : ComputableInPolyTime qn encUnary encUnary)
    (hbm : ∀ L, baseLen L + qn L ≤ maxVerLen L) : UniformDualOracleCircuit where
  width L := L + (qn L + 1) * muxWMax V baseLen qn L + 1
  outStart L := L + (qn L + 1) * muxWMax V baseLen qn L
  outLen _ := 1
  gates L :=
    if maxVerLen L + (qn L + 1) ≤ L then
      (List.range (qn L + 1)).flatMap (muxBlockGates V baseLen maxVerLen qn L)
    else []
  computableInPolyTime_width := by
    have := computableInPolyTime_muxWMax V hbase hqn
    fun_prop
  computableInPolyTime_outStart := by
    have := computableInPolyTime_muxWMax V hbase hqn
    fun_prop
  computableInPolyTime_outLen := .const 1
  computableInPolyTime_gates := by
    have hwm := computableInPolyTime_muxWMax V hbase hqn
    have hcond : ComputableInPolyTime
        (fun L => decide (maxVerLen L + (qn L + 1) ≤ L)) encUnary encBool :=
      ComputableInPolyTime.unary_le'
        (ComputableInPolyTime.unary_add' hmax (ComputableInPolyTime.unary_add' hqn (.const 1))) .id'
    have hblk : ComputableInPolyTime (fun p : ℕ × ℕ => muxBlockGates V baseLen maxVerLen qn p.1 p.2)
        (encPair encUnary encUnary) (encList DualOracleGateCode.enc) := by
      have hL : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
        .fst _ _
      have hk : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
        .snd _ _
      have hlenp := ComputableInPolyTime.unary_add' (hbase.comp hL) hk
      have hwmp := hwm.comp hL
      have hbstart := ComputableInPolyTime.unary_add' hL (ComputableInPolyTime.unary_mul' hk hwmp)
      have hfinal := ComputableInPolyTime.unary_add' hL
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.unary_add' (hqn.comp hL) (.const 1)) hwmp)
      have h1 : ComputableInPolyTime
          (fun p : ℕ × ℕ => (copyBlockCodes 0 (p.1 + p.2 * muxWMax V baseLen qn p.1)
            (baseLen p.1 + p.2)).map DualOracleGateCode.elem)
          (encPair encUnary encUnary) (encList DualOracleGateCode.enc) :=
        (ComputableInPolyTime.map (DualOracleGateCode.computableInPolyTime_elem .id')).comp
          (computableInPolyTime_copyBlockCodes (.const 0) hbstart hlenp)
      have h2 : ComputableInPolyTime
          (fun p : ℕ × ℕ => (V.gates (baseLen p.1 + p.2)).map
            (DualOracleGateCode.shift (p.1 + p.2 * muxWMax V baseLen qn p.1)))
          (encPair encUnary encUnary) (encList DualOracleGateCode.enc) :=
        ComputableInPolyTime.mapWithInput (V.computableInPolyTime_gates.comp hlenp)
          (DualOracleGateCode.computableInPolyTime_shift (hbstart.comp (.fst _ _)) (.snd _ _))
      have hctrl1 := ComputableInPolyTime.unary_add' (hmax.comp hL) hk
      have hctrl2 := ComputableInPolyTime.unary_add' hbstart
        (V.computableInPolyTime_outStart.comp hlenp)
      have hctrls : ComputableInPolyTime
          (fun p : ℕ × ℕ => [maxVerLen p.1 + p.2,
            p.1 + p.2 * muxWMax V baseLen qn p.1 + V.outStart (baseLen p.1 + p.2)])
          (encPair encUnary encUnary) (encList encUnary) :=
        (ComputableInPolyTime.cons encUnary).comp
          (hctrl1.prod ((ComputableInPolyTime.cons encUnary).comp (hctrl2.prod (.const []))))
      have h3 : ComputableInPolyTime
          (fun p : ℕ × ℕ => [DualOracleGateCode.elem (false,
            p.1 + (qn p.1 + 1) * muxWMax V baseLen qn p.1,
            [maxVerLen p.1 + p.2,
             p.1 + p.2 * muxWMax V baseLen qn p.1 + V.outStart (baseLen p.1 + p.2)])])
          (encPair encUnary encUnary) (encList DualOracleGateCode.enc) :=
        (ComputableInPolyTime.cons DualOracleGateCode.enc).comp
          ((DualOracleGateCode.computableInPolyTime_elem
            ((ComputableInPolyTime.const false).prod (hfinal.prod hctrls))).prod (.const []))
      exact (ComputableInPolyTime.listAppend DualOracleGateCode.enc).comp
        (((ComputableInPolyTime.listAppend DualOracleGateCode.enc).comp (h1.prod h2)).prod h3)
    have hflat : ComputableInPolyTime
        (fun L => (List.range (qn L + 1)).flatMap (muxBlockGates V baseLen maxVerLen qn L))
        encUnary (encList DualOracleGateCode.enc) :=
      (ComputableInPolyTime.flatten DualOracleGateCode.enc).comp
        (ComputableInPolyTime.mapWithInput
          (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' hqn (.const 1))) hblk)
    exact (hcond.ite' hflat (.const [])).of_enc_eq fun L =>
      congrArg (encList DualOracleGateCode.enc) (by simp only [decide_eq_true_eq])
  le_width L := by omega
  out_le_width L := by omega
  width_pos L := by omega
  wellFormed L c hc := by
    split_ifs at hc with hle
    · obtain ⟨k, hk, hc⟩ := List.mem_flatMap.mp hc
      have hk' := List.mem_range.mp hk
      have hwm := le_muxWMax V baseLen qn L k hk'
      have hblk_le : L + k * muxWMax V baseLen qn L + muxWMax V baseLen qn L ≤
          L + (qn L + 1) * muxWMax V baseLen qn L := by
        have : (k + 1) * muxWMax V baseLen qn L ≤ (qn L + 1) * muxWMax V baseLen qn L :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hv_le := V.le_width (baseLen L + k)
      have hv_out := V.out_le_width (baseLen L + k)
      have hv_pos := hVout (baseLen L + k)
      have hbmL := hbm L
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
          exact (isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega) g hg).2
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
          exact (V.wellFormed _ c' hc').shift (by omega)
      · obtain rfl := List.mem_singleton.mp hc
        refine ⟨by simp, by simp; omega, fun a ha => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> omega
    · simp at hc

@[simp] theorem outLen_muxVerifier (V : UniformDualOracleCircuit) (hVout : ∀ n, 0 < V.outLen n)
    (baseLen maxVerLen qn : ℕ → ℕ)
    (hbase : ComputableInPolyTime baseLen encUnary encUnary)
    (hmax : ComputableInPolyTime maxVerLen encUnary encUnary)
    (hqn : ComputableInPolyTime qn encUnary encUnary)
    (hbm : ∀ L, baseLen L + qn L ≤ maxVerLen L) (L : ℕ) :
    (muxVerifier V hVout baseLen maxVerLen qn hbase hmax hqn hbm).outLen L = 1 := by
  simp [muxVerifier]

theorem isProofFree_muxVerifier (V : UniformDualOracleCircuit) (hVp : V.IsProofFree)
    (hVout : ∀ n, 0 < V.outLen n) (baseLen maxVerLen qn : ℕ → ℕ)
    (hbase : ComputableInPolyTime baseLen encUnary encUnary)
    (hmax : ComputableInPolyTime maxVerLen encUnary encUnary)
    (hqn : ComputableInPolyTime qn encUnary encUnary)
    (hbm : ∀ L, baseLen L + qn L ≤ maxVerLen L) :
    (muxVerifier V hVout baseLen maxVerLen qn hbase hmax hqn hbm).IsProofFree := fun L => by
  rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
  intro c hc; dsimp only [muxVerifier] at hc
  split_ifs at hc
  · obtain ⟨k, _, hc⟩ := List.mem_flatMap.mp hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        have h0 := List.countP_eq_zero.mp (hVp _) c' hc'
        cases c' <;> simp at h0 ⊢
    · obtain rfl := List.mem_singleton.mp hc; simp
  · simp at hc

theorem isOracleFree_muxVerifier (V : UniformDualOracleCircuit) (hVo : V.IsOracleFree)
    (hVout : ∀ n, 0 < V.outLen n) (baseLen maxVerLen qn : ℕ → ℕ)
    (hbase : ComputableInPolyTime baseLen encUnary encUnary)
    (hmax : ComputableInPolyTime maxVerLen encUnary encUnary)
    (hqn : ComputableInPolyTime qn encUnary encUnary)
    (hbm : ∀ L, baseLen L + qn L ≤ maxVerLen L) :
    (muxVerifier V hVout baseLen maxVerLen qn hbase hmax hqn hbm).IsOracleFree := fun L => by
  rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
  intro c hc; dsimp only [muxVerifier] at hc
  split_ifs at hc
  · obtain ⟨k, _, hc⟩ := List.mem_flatMap.mp hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        have h0 := List.countP_eq_zero.mp (hVo _) c' hc'
        cases c' <;> simp at h0 ⊢
    · obtain rfl := List.mem_singleton.mp hc; simp
  · simp at hc

/-- **Exact acceptance probability of `muxVerifier`**: on a packed input with a one-hot selector
active at index `k₀ ≤ qn |packed|`, the acceptance probability equals
`V.acceptProb O [] (packed.take (baseLen |packed| + k₀))`. -/
theorem acceptProb_muxVerifier (V : UniformDualOracleCircuit) (hVp : V.IsProofFree)
    (hVout : ∀ n, 0 < V.outLen n) (baseLen maxVerLen qn : ℕ → ℕ)
    (hbase : ComputableInPolyTime baseLen encUnary encUnary)
    (hmax : ComputableInPolyTime maxVerLen encUnary encUnary)
    (hqn : ComputableInPolyTime qn encUnary encUnary)
    (hbm : ∀ L, baseLen L + qn L ≤ maxVerLen L)
    (O : Set (List Bool)) (y packed : List Bool) (k₀ : ℕ)
    (hL_ok : maxVerLen packed.length + (qn packed.length + 1) ≤ packed.length)
    (hk₀ : k₀ ≤ qn packed.length)
    (hsel : ∀ j < qn packed.length + 1,
      packed.getD (maxVerLen packed.length + j) false = decide (j = k₀)) :
    (muxVerifier V hVout baseLen maxVerLen qn hbase hmax hqn hbm).acceptProb O y packed =
      V.acceptProb O [] (packed.take (baseLen packed.length + k₀)) := by
  classical
  let L := packed.length
  let base := baseLen L
  let selStart := maxVerLen L
  let qL := qn L
  let wm := muxWMax V baseLen qn L
  let finalOut := L + (qL + 1) * wm
  let W := finalOut + 1
  let finalFin : Fin W := ⟨finalOut, by omega⟩
  let verIn := packed.take (base + k₀)
  have hL_ok' : selStart + (qL + 1) ≤ L := hL_ok
  have hk₀' : k₀ ≤ qL := hk₀
  have hbmL : base + qL ≤ selStart := hbm L
  have hverIn_len : verIn.length = base + k₀ := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  let state (k : ℕ) : Qubits W :=
    Circuit.eval (DualOracleGateCode.toCircuit W O y
        ((List.range k).flatMap (muxBlockGates V baseLen maxVerLen qn L)))
      (ket (inputState W packed))
  have hnorm_state (k : ℕ) : ‖state k‖ = 1 := by
    rw [Circuit.norm_eval, norm_ket]
  have hinv : ∀ k ≤ qL + 1,
      (∀ Z : Fin W → Bool, (state k).ofLp Z ≠ 0 →
        (∀ j < L, readBit Z j = packed.getD j false) ∧
        (∀ j, L + k * wm ≤ j → j < finalOut → readBit Z j = false)) ∧
      (k ≤ k₀ → ∀ Z : Fin W → Bool, (state k).ofLp Z ≠ 0 → Z finalFin = false) ∧
      (k₀ < k → measureProb (state k) (Finset.univ.filter fun Z : Fin W → Bool =>
          Z finalFin = true) = V.acceptProb O [] verIn) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hst0 : state 0 = ket (inputState W packed) := by
        simp [state, DualOracleGateCode.toCircuit_nil, Circuit.eval_nil]
      refine ⟨fun Z hZ => ?_, fun _ Z hZ => ?_, fun h => absurd h (Nat.not_lt_zero _)⟩
      · rw [hst0, ket_apply] at hZ
        have hZeq : Z = inputState W packed := by by_contra h; exact hZ (ite_eq_right h)
        subst hZeq
        refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
        · rw [readBit_inputState (by dsimp only [W, finalOut]; omega)]
        · exact readBit_inputState_of_le (by omega)
      · rw [hst0, ket_apply] at hZ
        have hZeq : Z = inputState W packed := by by_contra h; exact hZ (ite_eq_right h)
        subst hZeq
        rw [← readBit_fin (inputState W packed)]
        exact readBit_inputState_of_le (by dsimp only [finalFin, finalOut]; omega)
    | succ k ih =>
      intro hk
      obtain ⟨hsupp, hle_k₀, hgt_k₀⟩ := ih (by omega)
      have hwm_k : V.width (base + k) ≤ wm := le_muxWMax V baseLen qn L k hk
      have hblk_le : L + k * wm + wm ≤ finalOut := by
        have : (k + 1) * wm ≤ (qL + 1) * wm := Nat.mul_le_mul_right _ hk
        rw [Nat.add_mul, Nat.one_mul] at this; dsimp only [finalOut]; omega
      have hv_le := V.le_width (base + k)
      have hv_out := V.out_le_width (base + k)
      have hv_pos := hVout (base + k)
      let bStart := L + k * wm
      let wK := V.width (base + k)
      let embK : Fin wK ↪ Fin W := blockEmb bStart (by dsimp only [W, bStart, wK]; omega)
      let cbK := copyBlockCodes 0 bStart (base + k)
      let tofK : GateCode := (false, finalOut, [selStart + k, bStart + V.outStart (base + k)])
      have hcb_cl : GateCode.IsClassical W cbK :=
        isClassical_copyBlockCodes (Or.inl (by dsimp only [bStart]; omega))
          (by dsimp only [W, finalOut]; omega) (by dsimp only [W, bStart]; omega)
      have htof_cl : GateCode.IsClassical W [tofK] := fun g hg => by
        obtain rfl := List.mem_singleton.mp hg
        refine ⟨rfl, by simp, by simp; omega, fun a ha => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> dsimp only [W, finalOut, bStart] <;> omega
      let φ₁ := Circuit.eval (Circuit.ofCodes W cbK) (state k)
      let φ₂ := Circuit.eval (DualOracleGateCode.toCircuit W O y
        ((V.gates (base + k)).map (DualOracleGateCode.shift bStart))) φ₁
      have hstep_eq : state (k + 1) = Circuit.eval (Circuit.ofCodes W [tofK]) φ₂ := by
        dsimp only [state, φ₂, φ₁]
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          DualOracleGateCode.toCircuit_append, Circuit.eval_append]
        dsimp only [muxBlockGates]
        rw [DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_append,
          DualOracleGateCode.toCircuit_map_elem, Circuit.eval_append, Circuit.eval_append]
        have hsing : [DualOracleGateCode.elem tofK] = [tofK].map DualOracleGateCode.elem := rfl
        rw [hsing, DualOracleGateCode.toCircuit_map_elem]
      have hcb_read (Z : Fin W → Bool) (p : ℕ) :
          readBit (GateCode.classicalRun cbK Z) p =
            if bStart ≤ p ∧ p < bStart + (base + k) then
              readBit Z p ^^ readBit Z (p - bStart)
            else readBit Z p := by
        simpa only [Nat.zero_add] using readBit_classicalRun_copyBlockCodes (W := W)
          (src := 0) (dst := bStart) (len := base + k)
          (Or.inl (by dsimp only [bStart]; omega))
          (by dsimp only [W, finalOut]; omega)
          (by dsimp only [W, bStart]; omega) Z p
      have hφ₁_supp (Z : Fin W → Bool) (hZ : φ₁.ofLp Z ≠ 0) :
          (∀ j < L, readBit Z j = packed.getD j false) ∧
          (∀ j, L + (k + 1) * wm ≤ j → j < finalOut → readBit Z j = false) ∧
          (k ≤ k₀ → Z finalFin = false) := by
        have hex : ∃ Z₀ : Fin W →
          Bool, (state k).ofLp Z₀ ≠ 0 ∧ GateCode.classicalRun cbK Z₀ = Z := by
          by_contra hno; push Not at hno
          apply hZ
          dsimp only [φ₁]
          conv_lhs => rw [qubits_eq_sum_ket (state k), map_sum]
          simp_rw [map_smul, Circuit.eval_ofCodes_ket hcb_cl]
          simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          refine sum_eq_zero fun Z₀ _ => ?_
          by_cases h0 : (state k).ofLp Z₀ = 0
          · simp [h0]
          · rw [ite_eq_right (Ne.symm (hno Z₀ h0))]
        obtain ⟨Z₀, hZ₀, rfl⟩ := hex
        obtain ⟨h1, h2⟩ := hsupp Z₀ hZ₀
        refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_, fun hle => ?_⟩
        · rw [hcb_read, ite_eq_right (by dsimp only [bStart]; omega)]; exact h1 j hj
        · rw [hcb_read,
            ite_eq_right (by dsimp only [bStart]; rw [Nat.add_mul, Nat.one_mul] at hj1; omega)]
          exact h2 j (by rw [Nat.add_mul, Nat.one_mul] at hj1; omega) hj2
        · rw [← readBit_fin (GateCode.classicalRun cbK Z₀), hcb_read,
            ite_eq_right (by dsimp only [finalFin, finalOut, bStart]; omega), readBit_fin]
          exact hle_k₀ hle Z₀ hZ₀
      have hφ₂_eq : φ₂ = Circuit.eval (Circuit.mapWires embK
          (DualOracleGateCode.toCircuit wK O [] (V.gates (base + k)))) φ₁ := by
        dsimp only [φ₂]
        have hpf_eq : DualOracleGateCode.toCircuit wK O y (V.gates (base + k)) =
            DualOracleGateCode.toCircuit wK O [] (V.gates (base + k)) :=
          DualOracleGateCode.toCircuit_congr_of_proofQueryCount_eq_zero _ O y [] (hVp _)
        rw [DualOracleGateCode.eval_toCircuit_map_shift (show bStart + wK ≤ W by
            dsimp only [W, bStart, wK]; omega) O y (V.wellFormed _), hpf_eq]
      have hφ₂_supp (Z : Fin W → Bool) (hZ : φ₂.ofLp Z ≠ 0) :
          (∀ j < L, readBit Z j = packed.getD j false) ∧
          (∀ j, L + (k + 1) * wm ≤ j → j < finalOut → readBit Z j = false) ∧
          (k ≤ k₀ → Z finalFin = false) := by
        have hex : ∃ Z₁ : Fin W → Bool, φ₁.ofLp Z₁ ≠ 0 ∧ AgreeOff embK Z Z₁ := by
          by_contra hno; push Not at hno
          apply hZ
          rw [hφ₂_eq]
          conv_lhs => rw [qubits_eq_sum_ket φ₁, map_sum]
          simp_rw [map_smul]
          simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul]
          refine sum_eq_zero fun Z₁ _ => ?_
          by_cases h0 : φ₁.ofLp Z₁ = 0
          · simp [h0]
          · have hket : ket Z₁ = embedState embK Z₁ (ket (Z₁ ∘ embK)) := by
              rw [embedState_ket, glue_comp_of_agreeOff fun _ _ => rfl]
            rw [hket, Circuit.eval_mapWires_embedState, embedState_apply,
              ite_eq_right (hno Z₁ h0), mul_zero]
        obtain ⟨Z₁, hZ₁, hagree⟩ := hex
        obtain ⟨h1, h2, h3⟩ := hφ₁_supp Z₁ hZ₁
        have hnot_emb (p : ℕ) (hp : p < W) (hout : p < bStart ∨ bStart + wK ≤ p) :
            readBit Z p = readBit Z₁ p := by
          rw [readBit_of_lt _ hp, readBit_of_lt _ hp]
          exact hagree ⟨p, hp⟩ fun i hi => by
            have hv := congrArg Fin.val hi
            simp only [embK, blockEmb_apply_val] at hv; omega
        refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_, fun hle => ?_⟩
        · rw [hnot_emb j (by dsimp only [W, finalOut]; omega)
            (Or.inl (by dsimp only [bStart]; omega))]
          exact h1 j hj
        · rw [hnot_emb j (by dsimp only [W]; omega)
            (Or.inr (by dsimp only [bStart, wK]; rw [Nat.add_mul, Nat.one_mul] at hj1; omega))]
          exact h2 j hj1 hj2
        · rw [show Z finalFin = readBit Z finalOut from (readBit_fin Z finalFin).symm,
            hnot_emb finalOut (by dsimp only [W]; omega)
              (Or.inr (by dsimp only [bStart, wK]; omega))]
          exact (readBit_fin Z₁ finalFin).trans (h3 hle)
      have htof_read (Z : Fin W → Bool) (p : ℕ) :
          readBit (GateCode.classicalRun [tofK] Z) p =
            if p = finalOut then
              readBit Z finalOut ^^
                (readBit Z (selStart + k) && readBit Z (bStart + V.outStart (base + k)))
            else readBit Z p := by
        rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
        have hltW : finalOut < W := by dsimp only [W]; omega
        by_cases hp : p = finalOut
        · subst hp; simp [tofK, hltW]
        · simp [tofK, hp]
      refine ⟨fun Z hZ => ?_, fun hle Z hZ => ?_, fun hgt => ?_⟩
      · have hex : ∃ Z₂ : Fin W → Bool, φ₂.ofLp Z₂ ≠ 0 ∧ GateCode.classicalRun [tofK] Z₂ = Z := by
          by_contra hno; push Not at hno
          apply hZ
          rw [hstep_eq]
          conv_lhs => rw [qubits_eq_sum_ket φ₂, map_sum]
          simp_rw [map_smul, Circuit.eval_ofCodes_ket htof_cl]
          simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          refine sum_eq_zero fun Z₂ _ => ?_
          by_cases h0 : φ₂.ofLp Z₂ = 0
          · simp [h0]
          · rw [ite_eq_right (Ne.symm (hno Z₂ h0))]
        obtain ⟨Z₂, hZ₂, rfl⟩ := hex
        obtain ⟨h1, h2, _⟩ := hφ₂_supp Z₂ hZ₂
        refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩
        · rw [htof_read, ite_eq_right (by dsimp only [finalOut]; omega)]; exact h1 j hj
        · rw [htof_read, ite_eq_right (by omega)]; exact h2 j hj1 hj2
      · have hsel_false (Z₂ : Fin W → Bool) (hZ₂ : φ₂.ofLp Z₂ ≠ 0) :
            readBit Z₂ (selStart + k) = false := by
          rw [(hφ₂_supp Z₂ hZ₂).1 (selStart + k) (by omega), hsel k hk,
            decide_eq_false (by omega)]
        have hfix : state (k + 1) = φ₂ := by
          rw [hstep_eq]
          conv_lhs => rw [qubits_eq_sum_ket φ₂, map_sum]
          conv_rhs => rw [qubits_eq_sum_ket φ₂]
          refine sum_congr rfl fun Z₂ _ => ?_
          by_cases h0 : φ₂.ofLp Z₂ = 0
          · simp [h0]
          · rw [map_smul, Circuit.eval_ofCodes_ket htof_cl]
            congr 2; apply funext_readBit; intro p
            rw [htof_read, hsel_false Z₂ h0, Bool.false_and, Bool.xor_false]
            split_ifs with hp
            · subst hp; rfl
            · rfl
        rw [hfix] at hZ
        exact (hφ₂_supp Z hZ).2.2 (by omega)
      · by_cases heq : k = k₀
        · subst k
          let Base₀ : Finset (Fin W → Bool) :=
            Finset.univ.filter fun u : Fin W → Bool =>
              (∀ i : Fin wK, u (embK i) = false) ∧ (state k₀).ofLp u ≠ 0
          have hφ₀_decomp : state k₀ = ∑ u ∈ Base₀, (state k₀).ofLp u • ket u := by
            conv_lhs => rw [qubits_eq_sum_ket (state k₀)]
            rw [← sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ Base₀)]
            have hzero : ∑ u ∈ Finset.univ.filter (fun u => u ∉ Base₀),
                (state k₀).ofLp u • ket u = 0 := by
              refine sum_eq_zero fun u hu => ?_
              have hnot : u ∉ Base₀ := (mem_filter.mp hu).2
              by_cases h0 : (state k₀).ofLp u = 0
              · simp [h0]
              · exfalso; apply hnot
                refine mem_filter.mpr ⟨mem_univ u, fun i => ?_, h0⟩
                rw [← readBit_fin u]
                have hi_val : ((embK i : Fin W) : ℕ) = bStart + i.1 := by
                  simp [embK, blockEmb_apply_val]; omega
                rw [hi_val]
                exact (hsupp u h0).2 (bStart + i.1) (by dsimp only [bStart]; omega)
                  (by dsimp only [bStart]; omega)
            rw [hzero, add_zero]
            refine sum_congr (by ext u; simp) fun _ _ => rfl
          have hcb_on_base (u : Fin W → Bool) (hu : u ∈ Base₀) :
              GateCode.classicalRun cbK u = glue embK (inputState wK verIn) u := by
            have hu_supp := (mem_filter.mp hu).2.2
            have hu_zero := (mem_filter.mp hu).2.1
            apply funext_readBit; intro p
            by_cases hp : p < W
            · by_cases hblk : bStart ≤ p ∧ p < bStart + wK
              · let i : Fin wK := ⟨p - bStart, by omega⟩
                have hp_emb : p = ((embK i : Fin W) : ℕ) := by
                  simp [embK, blockEmb_apply_val, i]; omega
                rw [hp_emb, readBit_fin (glue embK (inputState wK verIn) u), glue_apply_emb,
                  ← readBit_fin (inputState wK verIn),
                  readBit_inputState (by rw [hverIn_len]; exact hv_le), ← hp_emb, hcb_read]
                by_cases hlt : p < bStart + (base + k₀)
                · rw [ite_eq_left ⟨hblk.1, hlt⟩]
                  have hu0 : readBit u p = false := by
                    rw [hp_emb, readBit_fin]; exact hu_zero i
                  rw [hu0, Bool.false_xor, (hsupp u hu_supp).1 (p - bStart) (by omega)]
                  simp only [verIn, List.getD_eq_getElem?_getD, List.getElem?_take, i,
                    ite_eq_left (show p - bStart < base + k₀ by omega)]
                · rw [ite_eq_right (by omega)]
                  have hu0 : readBit u p = false := by
                    rw [hp_emb, readBit_fin]; exact hu_zero i
                  rw [hu0, List.getD_eq_default _ _ (by rw [hverIn_len]; dsimp only [i]; omega)]
              · rw [GateCode.readBit_glue_of_forall_ne embK _ _ fun i => by
                    simp only [embK, blockEmb_apply_val]; omega,
                  hcb_read, ite_eq_right (by omega)]
            · rw [readBit_of_le _ (not_lt.mp hp), readBit_of_le _ (not_lt.mp hp)]
          let ψV : Qubits wK :=
            Circuit.eval (DualOracleGateCode.toCircuit wK O [] (V.gates (base + k₀)))
              (ket (inputState wK verIn))
          have hφ₂_tensor : φ₂ = ∑ u ∈ Base₀, (state k₀).ofLp u • embedState embK u ψV := by
            have hφ₁_eq : φ₁ = ∑ u ∈ Base₀, (state k₀).ofLp u •
                embedState embK u (ket (inputState wK verIn)) := by
              dsimp only [φ₁]
              conv_lhs => rw [hφ₀_decomp, map_sum]
              refine sum_congr rfl fun u hu => ?_
              rw [map_smul, Circuit.eval_ofCodes_ket hcb_cl, hcb_on_base u hu, embedState_ket]
            rw [hφ₂_eq, hφ₁_eq, map_sum]
            refine sum_congr rfl fun u _ => ?_
            rw [map_smul, Circuit.eval_mapWires_embedState]
          rw [hstep_eq, hφ₂_tensor, Circuit.measureProb_eval_ofCodes htof_cl]
          have hamp_φ₂ (Z : Fin W → Bool) :
              (∑ u ∈ Base₀, (state k₀).ofLp u • embedState embK u ψV).ofLp Z =
                ∑ u ∈ Base₀,
                  if AgreeOff embK Z u then (state k₀).ofLp u * ψV.ofLp (Z ∘ embK) else 0 := by
            simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
              embedState_apply, smul_eq_mul, mul_ite, mul_zero]
          have hsum_norm : ∑ u ∈ Base₀, ‖(state k₀).ofLp u‖ ^ 2 = 1 := by
            have h1 := hnorm_state k₀
            rw [hφ₀_decomp] at h1
            have hsq : ‖∑ u ∈ Base₀, (state k₀).ofLp u • ket u‖ ^ 2 = 1 := by rw [h1, one_pow]
            rw [← hsq, EuclideanSpace.norm_sq_eq]
            have hcoef (Z : Fin W → Bool) :
                (∑ u ∈ Base₀, (state k₀).ofLp u • ket u).ofLp Z =
                  if Z ∈ Base₀ then (state k₀).ofLp Z else 0 := by
              simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
                ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
              by_cases hZ : Z ∈ Base₀
              · rw [ite_eq_left hZ, sum_eq_single Z (fun _ _ h => ite_eq_right (Ne.symm h))
                  (fun h => absurd hZ h), ite_eq_left rfl]
              · rw [ite_eq_right hZ]
                exact sum_eq_zero fun u hu => ite_eq_right fun h => by subst h; exact hZ hu
            simp_rw [hcoef, apply_ite norm, norm_zero, apply_ite (fun x : ℝ => x ^ 2),
              zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
            rw [← sum_filter]
            refine sum_congr (by ext u; simp) fun u _ => rfl
          let proj₀ (Z : Fin W → Bool) : Fin W → Bool :=
            fun j => if ∃ i, embK i = j then false else Z j
          have hagree_base (Z : Fin W → Bool) {u : Fin W → Bool} (hu : u ∈ Base₀) :
              AgreeOff embK Z u ↔ u = proj₀ Z := by
            constructor
            · intro ha; funext j
              by_cases hj : ∃ i, embK i = j
              · obtain ⟨i, rfl⟩ := hj
                have hex : ∃ i', embK i' = embK i := ⟨i, rfl⟩
                simp only [proj₀, ite_eq_left hex]
                exact (mem_filter.mp hu).2.1 i
              · simp only [proj₀, ite_eq_right hj]
                exact (ha j fun i hi => hj ⟨i, hi⟩).symm
            · rintro rfl; intro j hj
              have hnot : ¬ ∃ i, embK i = j := by rintro ⟨i, hi⟩; exact hj i hi
              simp only [proj₀, ite_eq_right hnot]
          have hamp_clean (Z : Fin W → Bool) :
              ‖(∑ u ∈ Base₀, (state k₀).ofLp u • embedState embK u ψV).ofLp Z‖ ^ 2 =
                if proj₀ Z ∈ Base₀ then
                  ‖(state k₀).ofLp (proj₀ Z)‖ ^ 2 * ‖ψV.ofLp (Z ∘ embK)‖ ^ 2
                else 0 := by
            rw [hamp_φ₂]
            by_cases hp : proj₀ Z ∈ Base₀
            · rw [ite_eq_left hp, sum_eq_single (proj₀ Z)
                (fun u hu hne => ite_eq_right fun ha => hne ((hagree_base Z hu).mp ha))
                (fun h => absurd hp h),
                ite_eq_left ((hagree_base Z hp).mpr rfl), norm_mul, mul_pow]
            · rw [ite_eq_right hp]
              have h0 : ∑ u ∈ Base₀, (if AgreeOff embK Z u then
                  (state k₀).ofLp u * ψV.ofLp (Z ∘ embK) else 0) = 0 :=
                sum_eq_zero fun u hu => ite_eq_right fun ha => hp ((hagree_base Z hu).mp ha ▸ hu)
              rw [h0, norm_zero, zero_pow (by norm_num)]
          simp_rw [hamp_clean]
          have hbij : (∑ Z : Fin W → Bool,
              if GateCode.classicalRun [tofK] Z ∈
                  Finset.univ.filter (fun Z : Fin W → Bool => Z finalFin = true) then
                (if proj₀ Z ∈ Base₀ then
                  ‖(state k₀).ofLp (proj₀ Z)‖ ^ 2 * ‖ψV.ofLp (Z ∘ embK)‖ ^ 2 else 0)
              else 0) =
              ∑ p ∈ Base₀ ×ˢ (Finset.univ : Finset (Fin wK → Bool)),
                if p.2 ⟨V.outStart (base + k₀), by dsimp only [wK]; omega⟩ = true then
                  ‖(state k₀).ofLp p.1‖ ^ 2 * ‖ψV.ofLp p.2‖ ^ 2
                else 0 := by
            have hswap : ∀ Z : Fin W → Bool,
                (if GateCode.classicalRun [tofK] Z ∈
                    Finset.univ.filter (fun Z : Fin W → Bool => Z finalFin = true) then
                  (if proj₀ Z ∈ Base₀ then
                    ‖(state k₀).ofLp (proj₀ Z)‖ ^ 2 * ‖ψV.ofLp (Z ∘ embK)‖ ^ 2 else 0)
                else 0) =
                if proj₀ Z ∈ Base₀ then
                  (if GateCode.classicalRun [tofK] Z ∈
                      Finset.univ.filter (fun Z : Fin W → Bool => Z finalFin = true) then
                    ‖(state k₀).ofLp (proj₀ Z)‖ ^ 2 * ‖ψV.ofLp (Z ∘ embK)‖ ^ 2 else 0)
                else 0 := fun Z => by split_ifs <;> rfl
            simp_rw [hswap]
            rw [← sum_filter (p := fun Z => proj₀ Z ∈ Base₀)]
            refine Finset.sum_bij (fun Z _ => (proj₀ Z, Z ∘ embK)) ?_ ?_ ?_ ?_
            · intro Z hZ; exact mem_product.mpr ⟨(mem_filter.mp hZ).2, mem_univ _⟩
            · intro Z₁ _ Z₂ _ h
              have h1 : proj₀ Z₁ = proj₀ Z₂ := congrArg Prod.fst h
              have h2 : Z₁ ∘ embK = Z₂ ∘ embK := congrArg Prod.snd h
              have hg (Z : Fin W → Bool) : glue embK (Z ∘ embK) (proj₀ Z) = Z :=
                glue_comp_of_agreeOff fun j hj => by
                  have hnot : ¬ ∃ i, embK i = j := by rintro ⟨i, hi⟩; exact hj i hi
                  simp only [proj₀, ite_eq_right hnot]
              rw [← hg Z₁, ← hg Z₂, h1, h2]
            · intro ⟨u, a⟩ hp
              have hu := (mem_product.mp hp).1
              have hpu : proj₀ (glue embK a u) = u :=
                ((hagree_base (glue embK a u) hu).mp (agreeOff_glue embK a u)).symm
              exact ⟨glue embK a u, mem_filter.mpr ⟨mem_univ _, hpu.symm ▸ hu⟩,
                Prod.ext hpu (glue_comp embK a u)⟩
            · intro Z hZ
              have hp : proj₀ Z ∈ Base₀ := (mem_filter.mp hZ).2
              have hZ_eq : Z = glue embK (Z ∘ embK) (proj₀ Z) :=
                (glue_comp_of_agreeOff fun j hj => by
                  have hnot : ¬ ∃ i, embK i = j := by rintro ⟨i, hi⟩; exact hj i hi
                  simp only [proj₀, ite_eq_right hnot]).symm
              have hu_supp := (mem_filter.mp hp).2.2
              have hZ_final : readBit Z finalOut = false := by
                rw [hZ_eq, GateCode.readBit_glue_of_forall_ne embK _ _ fun i => by
                    simp only [embK, blockEmb_apply_val]; dsimp only [bStart]; omega,
                  readBit_of_lt _ (by dsimp only [W]; omega)]
                exact hle_k₀ le_rfl (proj₀ Z) hu_supp
              have hZ_sel : readBit Z (selStart + k₀) = true := by
                rw [hZ_eq, GateCode.readBit_glue_of_forall_ne embK _ _ fun i => by
                    simp only [embK, blockEmb_apply_val]; dsimp only [bStart]; omega,
                  (hsupp (proj₀ Z) hu_supp).1 (selStart + k₀) (by omega),
                  hsel k₀ hk, decide_eq_true rfl]
              have hZ_out : readBit Z (bStart + V.outStart (base + k₀)) =
                  (Z ∘ embK) ⟨V.outStart (base + k₀), by dsimp only [wK]; omega⟩ := by
                have hpos : bStart + V.outStart (base + k₀) =
                    ((embK ⟨V.outStart (base + k₀), by dsimp only [wK]; omega⟩ : Fin W) : ℕ) := by
                  simp [embK, blockEmb_apply_val]; omega
                rw [hpos, readBit_fin, Function.comp_apply]
              refine if_congr ?_ rfl rfl
              simp only [mem_filter, mem_univ, true_and]
              rw [← readBit_fin (GateCode.classicalRun [tofK] Z),
                show (finalFin : ℕ) = finalOut from rfl, htof_read,
                ite_eq_left rfl, hZ_final, hZ_sel, hZ_out, Bool.true_and, Bool.false_xor]
          rw [hbij, sum_product]
          have hfact : (∑ u ∈ Base₀, ∑ a : Fin wK → Bool,
              if a ⟨V.outStart (base + k₀), by dsimp only [wK]; omega⟩ = true then
                ‖(state k₀).ofLp u‖ ^ 2 * ‖ψV.ofLp a‖ ^ 2 else 0) =
              (∑ u ∈ Base₀, ‖(state k₀).ofLp u‖ ^ 2) *
                (∑ a : Fin wK → Bool,
                  if a ⟨V.outStart (base + k₀), by dsimp only [wK]; omega⟩ = true then
                    ‖ψV.ofLp a‖ ^ 2 else 0) := by
            rw [sum_mul]
            refine sum_congr rfl fun u _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun a _ => by split_ifs <;> simp
          rw [hfact, hsum_norm, one_mul]
          have hgoal_ver : ∀ (m : ℕ) (hm : m = verIn.length),
              (∑ a : Fin (V.width m) → Bool,
                if a ⟨V.outStart m, by have := V.out_le_width m; have := hVout m; omega⟩ = true then
                  ‖(Circuit.eval (DualOracleGateCode.toCircuit (V.width m) O [] (V.gates m))
                    (ket (inputState (V.width m) verIn))).ofLp a‖ ^ 2
                else 0) = V.acceptProb O [] verIn := by
            rintro _ rfl
            rw [UniformDualOracleCircuit.acceptProb_eq_measureProb,
              UniformDualOracleCircuit.runState_eq_run]
            rw [Circuit.run, measureProb, onesAt, sum_filter]
            refine sum_congr rfl fun a _ => ?_
            refine if_congr ?_ rfl rfl
            simp only [List.forall_mem_singleton]
            have hlt : V.outStart verIn.length < V.width verIn.length := by
              have := V.out_le_width verIn.length; have := hVout verIn.length; omega
            exact ⟨fun h => ⟨hlt, h⟩, fun ⟨_, h⟩ => h⟩
          exact hgoal_ver (base + k₀) hverIn_len.symm
        · have hgt_prev : k₀ < k := by omega
          have hsel_false (Z₂ : Fin W → Bool) (hZ₂ : φ₂.ofLp Z₂ ≠ 0) :
              readBit Z₂ (selStart + k) = false := by
            rw [(hφ₂_supp Z₂ hZ₂).1 (selStart + k) (by omega), hsel k hk,
              decide_eq_false (by omega)]
          have hfix : state (k + 1) = φ₂ := by
            rw [hstep_eq]
            conv_lhs => rw [qubits_eq_sum_ket φ₂, map_sum]
            conv_rhs => rw [qubits_eq_sum_ket φ₂]
            refine sum_congr rfl fun Z₂ _ => ?_
            by_cases h0 : φ₂.ofLp Z₂ = 0
            · simp [h0]
            · rw [map_smul, Circuit.eval_ofCodes_ket htof_cl]
              congr 2; apply funext_readBit; intro p
              rw [htof_read, hsel_false Z₂ h0, Bool.false_and, Bool.xor_false]
              split_ifs with hp
              · subst hp; rfl
              · rfl
          rw [hfix, hφ₂_eq, measureProb_eval_mapWires_disjoint embK finalFin
            (fun i => by simp [Fin.ext_iff, embK, blockEmb_apply_val, finalFin, bStart]; omega)]
          have hcb_mp : measureProb φ₁ (Finset.univ.filter fun Z : Fin W → Bool =>
                Z finalFin = true) =
              measureProb (state k) (Finset.univ.filter fun Z : Fin W → Bool =>
                Z finalFin = true) := by
            dsimp only [φ₁]
            rw [Circuit.measureProb_eval_ofCodes hcb_cl, measureProb, sum_filter]
            refine sum_congr rfl fun Z _ => ?_
            refine if_congr ?_ rfl rfl
            simp only [mem_filter, mem_univ, true_and]
            rw [← readBit_fin (GateCode.classicalRun cbK Z), ← readBit_fin Z,
              show (finalFin : ℕ) = finalOut from rfl, hcb_read,
              ite_eq_right (by dsimp only [finalOut, bStart]; omega)]
          rw [hcb_mp, hgt_k₀ hgt_prev]
  have hfinal_inv := (hinv (qL + 1) le_rfl).2.2 (by omega)
  have hrun_eq :
      (muxVerifier V hVout baseLen maxVerLen qn hbase hmax hqn hbm).runState O y packed =
        state (qL + 1) := by
    rw [UniformDualOracleCircuit.runState_eq_run]; unfold muxVerifier
    dsimp only
    rw [ite_eq_left hL_ok]; rfl
  rw [UniformDualOracleCircuit.acceptProb_eq_measureProb]
  rw [hrun_eq]
  have hones_eq :
      onesAt W [(muxVerifier V hVout baseLen maxVerLen qn hbase hmax hqn hbm).outStart L] =
      Finset.univ.filter fun Z : Fin W → Bool => Z finalFin = true := by
    ext Z
    simp only [onesAt, mem_filter, mem_univ, true_and, List.forall_mem_singleton, muxVerifier,
      W, finalFin, finalOut, L, qL, wm]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by omega, h⟩⟩
  rw [show onesAt ((muxVerifier V hVout baseLen maxVerLen qn hbase hmax hqn hbm).width L)
      [(muxVerifier V hVout baseLen maxVerLen qn hbase hmax hqn hbm).outStart L] =
      Finset.univ.filter fun Z : Fin W → Bool => Z finalFin = true from hones_eq]
  exact hfinal_inv

end Papers.arxiv_2411_00946
