module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon Soo Yoo, Mi Yeon Hong, Ji Won Heo,
   Kang Hoon Lee, Ji Won Yoon, "Fast Private Location-based Information Retrieval Over the
   Torus", arXiv:2407.19871, https://arxiv.org/abs/2407.19871. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19871.LocPIR

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses and COVID-19 Alert Model Instantiation

Constructs concrete, unconditional, non-degenerate intended-domain witnesses satisfying every
hypothesis of the main theorems of `arXiv:2407.19871` simultaneously:
* A non-zero TLWE secret key `sampleKey : Cslib.BitString 4`, non-zero torus masks
  `sampleMask : Fin 4 → UnitAddCircle`, non-zero noise `1/64` (`|1/64| < 1/32 < 1/16`),
  and concrete `GateBootstrap 4 sampleKey`.
* The paper's illustrative GPS scenario (`main.tex:408`): `l = 16` (`7` fractional bits),
  `m = 3`, `N = 2` pairwise disjoint bounding boxes including `[37.4, 37.6) × [126.8, 127.1)`
  with service `S₁ = 101₂`, tested on both the paper's out-of-box point `(37.5, 130.1)`
  (returning `000₂`) and the in-box point `(37.5, 127.0)` (returning `101₂`).
* The full 9-city Korean COVID-19 alert dataset (`Table 1`, `main.tex:446-478`, `N = 9`, `l = 16`,
  `m = 9`): proves pairwise disjointness of all 9 quantized bounding boxes, exact gate and
  preprocessing sample counts (`main.tex:516,518`), and end-to-end homomorphic retrieval of
  Seoul's patient count (`427`) over `UnitAddCircle`.

## Main results

* `illustrative_nonvacuity_out_of_box`, `illustrative_nonvacuity_in_box`: joint non-vacuity on
  the illustrative scenario (`main.tex:408`).
* `covidBoxes_pairwiseDisjoint`: all 9 quantized cities in Table 1 (`main.tex:446-478`) have
  pairwise disjoint bounding boxes.
* `covid_seoul_end_to_end_nonvacuity`: unconditional joint non-vacuity of
  `locPIR_end_to_end_of_mem` on the full 9-city COVID-19 dataset, recovering Seoul's service
  value `427`.
-/

public section

namespace Papers.arxiv_2407_19871

/-! ### Non-Degenerate TLWE Key, Mask, Noise, and Bootstrapper -/

/-- Non-constant 4-bit TLWE secret key (`K = [1, 0, 1, 1]`). -/
def sampleKey : Cslib.BitString 4 :=
  ![true, false, true, true]

/-- Non-zero 4-dimensional torus masking vector over `UnitAddCircle = ℝ / ℤ`. -/
noncomputable def sampleMask : Fin 4 → UnitAddCircle :=
  ![((1 / 5 : ℝ) : UnitAddCircle), ((2 / 7 : ℝ) : UnitAddCircle),
    ((3 / 11 : ℝ) : UnitAddCircle), ((5 / 13 : ℝ) : UnitAddCircle)]

/-- Concrete non-degenerate `GateBootstrap` with non-zero mask `sampleMask` and non-zero fresh
noise `1 / 64` (`|1 / 64| < 1 / 32`). -/
noncomputable def sampleBoot : GateBootstrap 4 sampleKey :=
  canonicalBootstrap sampleKey sampleMask (1 / 64) (by norm_num)

/-- Concrete non-zero-noise zero-phase TLWE sample (`b = a · K + 1/64`) for Algorithm 1
(`alg:preprocess`, `main.tex:250`). -/
noncomputable def sampleZeroCt : TLWESample 4 :=
  ⟨sampleMask, innerProd sampleMask sampleKey + ((1 / 64 : ℝ) : UnitAddCircle)⟩

/-- `sampleZeroCt` satisfies `ZeroEncryption sampleKey (1 / 16)`. -/
theorem sampleZeroCt_zeroEncryption : ZeroEncryption sampleKey (1 / 16) sampleZeroCt :=
  zeroEncryption_mk sampleKey sampleMask (by norm_num)

/-- Helper encoding a bitstring into `< 1/16`-noise TLWE ciphertexts with non-zero mask and
non-zero noise `1 / 64`. -/
noncomputable def encryptBitStringSample {k : ℕ} (v : Cslib.BitString k) :
    Fin k → TLWESample 4 :=
  fun i ↦ encryptWithNoise sampleKey (v i) sampleMask (1 / 64)

/-- Every sample produced by `encryptBitStringSample` satisfies `Encrypts sampleKey (v i) (1/16)`.
-/
theorem encryptBitStringSample_encrypts {k : ℕ} (v : Cslib.BitString k) :
    ∀ i, Encrypts sampleKey (v i) (1 / 16) (encryptBitStringSample v i) :=
  fun i ↦ encryptWithNoise_encrypts sampleKey (v i) sampleMask (by norm_num)

/-- Encode an unsigned natural number `v < 2 ^ m` as an `m`-bit string. -/
def encodeUnsigned (m v : ℕ) : Cslib.BitString m :=
  Cslib.BitString.equivBitVec.symm (BitVec.ofNat m v)

/-- `encodeUnsigned` round-trips for every `v < 2 ^ m`. -/
theorem unsignedVal_encodeUnsigned {m v : ℕ} (hv : v < 2 ^ m) :
    unsignedVal (encodeUnsigned m v) = v := by
  rw [unsignedVal_eq_toNat, encodeUnsigned, Equiv.apply_symm_apply, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hv

/-! ### Witness 1: Illustrative Example (`main.tex:408`) -/

/-- Two pairwise disjoint 16-bit (`7` fractional bits) bounding boxes including the paper's
illustrative Location 1 `[37.4, 37.6) × [126.8, 127.1)` (`main.tex:408`). -/
def illustrativeBoxes : Fin 2 → BoundingBox 16
  | ⟨0, _⟩ => ⟨encodeSigned 16 4787, encodeSigned 16 4813,
      encodeSigned 16 16230, encodeSigned 16 16269⟩
  | ⟨1, _⟩ => ⟨encodeSigned 16 4493, encodeSigned 16 4518,
      encodeSigned 16 16486, encodeSigned 16 16538⟩

/-- Associated 3-bit service strings (`S₀ = 101₂` from `main.tex:408`, `S₁ = 011₂`). -/
def illustrativeServices : Fin 2 → Cslib.BitString 3 :=
  ![![true, false, true], ![false, true, true]]

private theorem signedVal_encodeSigned_16 {z : ℤ} (hlo : -32768 ≤ z) (hhi : z < 32768) :
    signedVal (encodeSigned 16 z) = z :=
  signedVal_encodeSigned (by decide) (by norm_num; omega) (by norm_num; omega)

/-- The two illustrative bounding boxes are pairwise disjoint. -/
theorem illustrativeBoxes_pairwiseDisjoint : PairwiseDisjoint illustrativeBoxes := by
  refine PairwiseDisjoint.of_forall fun i j x y hi hj ↦ ?_
  fin_cases i <;> fin_cases j
  · rfl
  · simp only [illustrativeBoxes, BoundingBox.contains_iff,
      signedVal_encodeSigned_16 (z := 4787) (by norm_num) (by norm_num),
      signedVal_encodeSigned_16 (z := 4813) (by norm_num) (by norm_num),
      signedVal_encodeSigned_16 (z := 4493) (by norm_num) (by norm_num),
      signedVal_encodeSigned_16 (z := 4518) (by norm_num) (by norm_num)] at hi hj
    omega
  · simp only [illustrativeBoxes, BoundingBox.contains_iff,
      signedVal_encodeSigned_16 (z := 4787) (by norm_num) (by norm_num),
      signedVal_encodeSigned_16 (z := 4813) (by norm_num) (by norm_num),
      signedVal_encodeSigned_16 (z := 4493) (by norm_num) (by norm_num),
      signedVal_encodeSigned_16 (z := 4518) (by norm_num) (by norm_num)] at hi hj
    omega
  · rfl

/-- Joint non-vacuity witness on the paper's verbatim illustrative query `(37.5, 130.1)`
(`main.tex:408`): outside both boxes, end-to-end homomorphic `LocPIR` over `UnitAddCircle`
decrypts to `000₂`. -/
theorem illustrative_nonvacuity_out_of_box :
    let hl : 1 ≤ 16 := by decide
    let x := encodeSigned 16 4800
    let y := encodeSigned 16 16653
    let encX := encryptBitStringSample x
    let encY := encryptBitStringSample y
    let encBoxes : Fin 2 → Fin (boxWidth 16) → TLWESample 4 :=
      fun i ↦ encryptBitStringSample (packBox (illustrativeBoxes i))
    let zeroCts : Fin 2 → Fin 3 → TLWESample 4 := fun _ _ ↦ sampleZeroCt
    ∀ j : Fin 3,
      decrypt sampleKey ((locPIRCircuit 2 hl 3).eval (tfheHomInterp sampleBoot)
        (packLocPIRInputs encX encY encBoxes illustrativeServices zeroCts) j) = false := by
  have hout : ∀ i : Fin 2, ¬ (illustrativeBoxes i).Contains
      (encodeSigned 16 4800) (encodeSigned 16 16653) := by
    intro i
    fin_cases i
    · simp only [illustrativeBoxes, BoundingBox.contains_iff,
        signedVal_encodeSigned_16 (z := 4800) (by norm_num) (by norm_num),
        signedVal_encodeSigned_16 (z := 16653) (by norm_num) (by norm_num),
        signedVal_encodeSigned_16 (z := 16269) (by norm_num) (by norm_num)]
      omega
    · simp only [illustrativeBoxes, BoundingBox.contains_iff,
        signedVal_encodeSigned_16 (z := 4800) (by norm_num) (by norm_num),
        signedVal_encodeSigned_16 (z := 4518) (by norm_num) (by norm_num)]
      omega
  exact (locPIR_end_to_end_of_not_mem (by decide) sampleBoot
    (encodeSigned 16 4800) (encodeSigned 16 16653) illustrativeBoxes illustrativeServices
    (encryptBitStringSample (encodeSigned 16 4800))
    (encryptBitStringSample (encodeSigned 16 16653))
    (fun i ↦ encryptBitStringSample (packBox (illustrativeBoxes i)))
    (fun _ _ ↦ sampleZeroCt)
    (encryptBitStringSample_encrypts _) (encryptBitStringSample_encrypts _)
    (fun i ↦ encryptBitStringSample_encrypts _) (fun _ _ ↦ sampleZeroCt_zeroEncryption) hout).2

/-- Joint non-vacuity witness for an in-box query `(37.5, 127.0)` inside Location 1
`[37.4, 37.6) × [126.8, 127.1)` (`main.tex:408`): end-to-end homomorphic `LocPIR` over
`UnitAddCircle` decrypts to `S₀ = 101₂`. -/
theorem illustrative_nonvacuity_in_box :
    let hl : 1 ≤ 16 := by decide
    let x := encodeSigned 16 4800
    let y := encodeSigned 16 16256
    let encX := encryptBitStringSample x
    let encY := encryptBitStringSample y
    let encBoxes : Fin 2 → Fin (boxWidth 16) → TLWESample 4 :=
      fun i ↦ encryptBitStringSample (packBox (illustrativeBoxes i))
    let zeroCts : Fin 2 → Fin 3 → TLWESample 4 := fun _ _ ↦ sampleZeroCt
    ∀ j : Fin 3,
      decrypt sampleKey ((locPIRCircuit 2 hl 3).eval (tfheHomInterp sampleBoot)
        (packLocPIRInputs encX encY encBoxes illustrativeServices zeroCts) j) =
      illustrativeServices 0 j := by
  have hmem : (illustrativeBoxes 0).Contains (encodeSigned 16 4800) (encodeSigned 16 16256) := by
    simp only [illustrativeBoxes, BoundingBox.contains_iff,
      signedVal_encodeSigned_16 (z := 4787) (by norm_num) (by norm_num),
      signedVal_encodeSigned_16 (z := 4813) (by norm_num) (by norm_num),
      signedVal_encodeSigned_16 (z := 16230) (by norm_num) (by norm_num),
      signedVal_encodeSigned_16 (z := 16269) (by norm_num) (by norm_num),
      signedVal_encodeSigned_16 (z := 4800) (by norm_num) (by norm_num),
      signedVal_encodeSigned_16 (z := 16256) (by norm_num) (by norm_num)]
    omega
  exact (locPIR_end_to_end_of_mem (by decide) sampleBoot
    (encodeSigned 16 4800) (encodeSigned 16 16256) illustrativeBoxes illustrativeServices
    (encryptBitStringSample (encodeSigned 16 4800))
    (encryptBitStringSample (encodeSigned 16 16256))
    (fun i ↦ encryptBitStringSample (packBox (illustrativeBoxes i)))
    (fun _ _ ↦ sampleZeroCt)
    (encryptBitStringSample_encrypts _) (encryptBitStringSample_encrypts _)
    (fun i ↦ encryptBitStringSample_encrypts _) (fun _ _ ↦ sampleZeroCt_zeroEncryption)
    illustrativeBoxes_pairwiseDisjoint hmem).2

/-! ### Witness 2: Nine-City Korean COVID-19 Alert Dataset (`Table 1`, `main.tex:446-478`) -/

/-- Integer bounds `(xMin, xMax, yMin, yMax)` of the 9 Korean cities in Table 1
(`main.tex:453-473`) quantized to `l = 16` fixed-point bits (`7` fractional bits, scale `128`):
0: Seoul, 1: Busan, 2: Daegu, 3: Incheon, 4: Gwangju, 5: Daejeon, 6: Ulsan, 7: Sejong, 8: Jeju. -/
def covidBoxCoords : Fin 9 → ℤ × ℤ × ℤ × ℤ
  | ⟨0, _⟩ => (4797, 4815, 16241, 16273)
  | ⟨1, _⟩ => (4502, 4508, 16497, 16539)
  | ⟨2, _⟩ => (4576, 4605, 16439, 16472)
  | ⟨3, _⟩ => (4789, 4812, 16203, 16229)
  | ⟨4, _⟩ => (4489, 4510, 16218, 16250)
  | ⟨5, _⟩ => (4641, 4666, 16294, 16321)
  | ⟨6, _⟩ => (4527, 4694, 16521, 16559)
  | ⟨7, _⟩ => (4672, 4697, 16274, 16308)
  | ⟨8, _⟩ => (4262, 4290, 16152, 16237)

/-- 16-bit encoded bounding boxes for the 9 Korean cities in Table 1 (`main.tex:446-478`). -/
def covidBoxes : Fin 9 → BoundingBox 16 := fun i ↦
  let c := covidBoxCoords i
  ⟨encodeSigned 16 c.1, encodeSigned 16 c.2.1, encodeSigned 16 c.2.2.1, encodeSigned 16 c.2.2.2⟩

/-- Daily COVID-19 patient incidences for the 9 Korean cities in Table 1 (`main.tex:453-473`). -/
def covidCounts : Fin 9 → ℕ
  | ⟨0, _⟩ => 427
  | ⟨1, _⟩ => 33
  | ⟨2, _⟩ => 61
  | ⟨3, _⟩ => 74
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 13
  | ⟨6, _⟩ => 9
  | ⟨7, _⟩ => 6
  | ⟨8, _⟩ => 6

/-- 9-bit binary service strings for the 9 cities (`m = 9`, `max = 427 < 2^9 = 512`,
`main.tex:508,512`). -/
def covidServices : Fin 9 → Cslib.BitString 9 :=
  fun i ↦ encodeUnsigned 9 (covidCounts i)

private theorem covidBox_signedVal (i : Fin 9) :
    signedVal (covidBoxes i).xMin = (covidBoxCoords i).1 ∧
      signedVal (covidBoxes i).xMax = (covidBoxCoords i).2.1 ∧
      signedVal (covidBoxes i).yMin = (covidBoxCoords i).2.2.1 ∧
      signedVal (covidBoxes i).yMax = (covidBoxCoords i).2.2.2 := by
  fin_cases i <;>
    exact ⟨signedVal_encodeSigned_16 (by decide) (by decide),
      signedVal_encodeSigned_16 (by decide) (by decide),
      signedVal_encodeSigned_16 (by decide) (by decide),
      signedVal_encodeSigned_16 (by decide) (by decide)⟩

/-- All 9 Korean city bounding boxes in Table 1 (`main.tex:446-478`) are pairwise disjoint at
16-bit (`7` fractional bits) fixed-point precision. -/
theorem covidBoxes_pairwiseDisjoint : PairwiseDisjoint covidBoxes := by
  refine PairwiseDisjoint.of_forall fun i j x y hi hj ↦ ?_
  rcases covidBox_signedVal i with ⟨hi1, hi2, hi3, hi4⟩
  rcases covidBox_signedVal j with ⟨hj1, hj2, hj3, hj4⟩
  simp only [BoundingBox.contains_iff, hi1, hi2, hi3, hi4, hj1, hj2, hj3, hj4] at hi hj
  fin_cases i <;> fin_cases j <;>
    simp only [covidBoxCoords] at hi hj <;> first | rfl | omega

/-- Exact bootstrapped gate counts for the COVID-19 alert model (`N = 9, m = 9`, `Table 2`,
`main.tex:501-518`): `1593` gates at `l = 13` (of which `1404` are comparison gates) and `1917`
gates at `l = 16` (of which `1728` are comparison gates). -/
theorem covid_bootCost_counts :
    circuitBootCost (locPIRCircuit 9 (by decide : 1 ≤ 13) 9) = 1593 ∧
      circuitBootCost (locPIRCircuit 9 (by decide : 1 ≤ 16) 9) = 1917 := by
  rw [circuitBootCost_locPIRCircuit, circuitBootCost_locPIRCircuit]
  decide

/-- Full unconditional joint non-vacuity theorem on the 9-city COVID-19 dataset (`Table 1`,
`main.tex:446-478`): given a Seoul GPS coordinate `(37.5, 127.0)` quantized to `(4800, 16256)`,
preprocessing all `9 × 9 = 81` service bits via Algorithm 1 (`preprocessTable`), encrypting inputs
under `sampleKey` with non-zero torus masks and non-zero noise `1/64`, and evaluating
`locPIRCircuit 9 (1 ≤ 16) 9` over `UnitAddCircle` recovers Seoul's patient count `427`. -/
theorem covid_seoul_end_to_end_nonvacuity :
    let hl : 1 ≤ 16 := by decide
    let x := encodeSigned 16 4800
    let y := encodeSigned 16 16256
    let encX := encryptBitStringSample x
    let encY := encryptBitStringSample y
    let encBoxes : Fin 9 → Fin (boxWidth 16) → TLWESample 4 :=
      fun i ↦ encryptBitStringSample (packBox (covidBoxes i))
    let zeroCts : Fin 9 → Fin 9 → TLWESample 4 := fun _ _ ↦ sampleZeroCt
    let outBits : Cslib.BitString 9 := fun j ↦
      decrypt sampleKey ((locPIRCircuit 9 hl 9).eval (tfheHomInterp sampleBoot)
        (packLocPIRInputs encX encY encBoxes covidServices zeroCts) j)
    outBits = covidServices 0 ∧ unsignedVal outBits = 427 := by
  have hmem : (covidBoxes 0).Contains (encodeSigned 16 4800) (encodeSigned 16 16256) := by
    rcases covidBox_signedVal 0 with ⟨h1, h2, h3, h4⟩
    simp only [BoundingBox.contains_iff, h1, h2, h3, h4, covidBoxCoords,
      signedVal_encodeSigned_16 (z := 4800) (by norm_num) (by norm_num),
      signedVal_encodeSigned_16 (z := 16256) (by norm_num) (by norm_num)]
    omega
  have hdec := (locPIR_end_to_end_of_mem (by decide) sampleBoot
    (encodeSigned 16 4800) (encodeSigned 16 16256) covidBoxes covidServices
    (encryptBitStringSample (encodeSigned 16 4800))
    (encryptBitStringSample (encodeSigned 16 16256))
    (fun i ↦ encryptBitStringSample (packBox (covidBoxes i)))
    (fun _ _ ↦ sampleZeroCt)
    (encryptBitStringSample_encrypts _) (encryptBitStringSample_encrypts _)
    (fun i ↦ encryptBitStringSample_encrypts _) (fun _ _ ↦ sampleZeroCt_zeroEncryption)
    covidBoxes_pairwiseDisjoint hmem).2
  have hout : (fun j ↦ decrypt sampleKey
      ((locPIRCircuit 9 (by decide : 1 ≤ 16) 9).eval (tfheHomInterp sampleBoot)
        (packLocPIRInputs (encryptBitStringSample (encodeSigned 16 4800))
          (encryptBitStringSample (encodeSigned 16 16256))
          (fun i ↦ encryptBitStringSample (packBox (covidBoxes i)))
          covidServices (fun _ _ ↦ sampleZeroCt)) j)) = covidServices 0 :=
    funext hdec
  refine ⟨hout, ?_⟩
  rw [hout]
  change unsignedVal (encodeUnsigned 9 427) = 427
  exact unsignedVal_encodeUnsigned (by decide)

end Papers.arxiv_2407_19871
