module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Shokry, Amr Elmasry, Ayman
   Khalafallah, Amr Aly, "Verifying Shortest Paths in Linear Time", arXiv:2412.06121,
   https://arxiv.org/abs/2412.06121. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06121.Correctness
public import CslibFrontier.Algorithms.WordRAM.BellmanFord
public import CslibFrontier.Computability.GenericRAM.Signed.Fits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Input Layout for Shortest-Path Certification

Input encoding, memory-readback lemmas, and linear word-size envelope for the Word-RAM
implementation of Algorithm 1 (`Certify(G, s, D[v])`, `main.tex:174-206`) from Shokry,
Elmasry, Khalafallah, and Aly, *Verifying Shortest Paths in Linear Time* (`arXiv:2412.06121`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2412_06121.CertInstance`: integer-weighted directed graph together with a
  candidate distance vector `cert : Fin graph.n → WithTop ℤ`.
* `Papers.arxiv_2412_06121.CertInstance.encode`: CSR + certificate word-list encoding.
* `Papers.arxiv_2412_06121.CertInstance.distBase`, `visBase`, `stkBase`, `wordBound`:
  workspace base addresses and linear word-size envelope.
* `Papers.arxiv_2412_06121.validCertSet`: language of valid shortest-path certificates.

## Main results

* `Papers.arxiv_2412_06121.CertInstance.init_len`, `init_n`, `init_source`, `init_offset`,
  `init_target`, `init_weight`, `init_cert`, `init_past`: initial memory readback lemmas.
* `Papers.arxiv_2412_06121.CertInstance.inputFits_encode`: `InputFits` certificate under
  `Fits w I.wordBound`.
* `Papers.arxiv_2412_06121.mem_validCertSet_iff_certify`: membership equivalence with
  Algorithm 1 (`certify`).
-/

public section

namespace Papers.arxiv_2412_06121

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.Lean.BellmanFord
open Cslib.Algorithms.WordRAM
open Cslib.Algorithms.WordRAM.BellmanFord

/-! ### Certification instances and word-list encoding -/

/-- A single-source shortest-path certification instance on `Fin n` with signed integer arc
weights: a weighted directed graph `graph` and a candidate distance certificate `cert`. -/
@[ext]
structure CertInstance where
  /-- Weighted directed graph and source vertex. -/
  graph : Cslib.Algorithms.WordRAM.BellmanFord.Instance
  /-- Prover's claimed shortest-path distance `D[v]` for each vertex `v`. -/
  cert : Fin graph.n → WithTop ℤ

namespace CertInstance

variable (I : CertInstance)

/-- Maximum absolute value among all finite certificate entries (`0` if all are `⊤`). -/
def maxAbsCert : ℕ :=
  Finset.univ.sup fun v =>
    match I.cert v with
    | ⊤ => 0
    | (z : ℤ) => z.natAbs

/-- Every finite certificate entry has absolute value at most `I.maxAbsCert`. -/
theorem natAbs_le_maxAbsCert {v : Fin I.graph.n} {z : ℤ} (hz : I.cert v = z) :
    z.natAbs ≤ I.maxAbsCert := by
  have hsup := Finset.le_sup
    (f := fun u : Fin I.graph.n => match I.cert u with | ⊤ => 0 | (a : ℤ) => a.natAbs)
    (Finset.mem_univ v)
  simpa only [maxAbsCert, hz] using hsup

/-- Upper bound on `I.maxAbsCert` from a uniform bound on finite certificate entries. -/
theorem maxAbsCert_le {B : ℕ} (hB : ∀ v (z : ℤ), I.cert v = z → z.natAbs ≤ B) :
    I.maxAbsCert ≤ B := by
  unfold maxAbsCert
  refine Finset.sup_le fun v _ => ?_
  cases h : I.cert v with
  | top => exact Nat.zero_le B
  | coe z => exact hB v z h

/-- Word-list encoding of `(I.graph, I.cert)`: the CSR encoding `I.graph.encode` followed by the
`n` encoded certificate values `[encodeDist (I.cert 0), …, encodeDist (I.cert (n - 1))]`. -/
def encode : List ℕ :=
  I.graph.encode ++ (List.finRange I.graph.n).map fun v => encodeDist (I.cert v)

/-- Length of the encoded input list: `2 * n + 2 * m + 3`. -/
theorem encode_length : I.encode.length = 2 * I.graph.n + 2 * I.graph.m + 3 := by
  simp only [encode, List.length_append, List.length_map, List.length_finRange,
    I.graph.encode_length]
  omega

/-- Memory base address of the `n`-word certificate table in `Data.init I.encode`. -/
def distBase : ℕ := I.graph.n + 2 * I.graph.m + 4

/-- Memory base address of the `n`-word visited array in `Data.init I.encode`. -/
def visBase : ℕ := 2 * I.graph.n + 2 * I.graph.m + 4

/-- Memory base address of the `n`-word DFS stack in `Data.init I.encode`. -/
def stkBase : ℕ := 3 * I.graph.n + 2 * I.graph.m + 4

/-- The certificate table starts immediately after the CSR graph encoding (`addr 0` plus the
graph words). -/
theorem graph_encode_length_succ : I.graph.encode.length + 1 = I.distBase := by
  rw [I.graph.encode_length]; unfold distBase; omega

/-- Every CSR graph address (`< n + 2 * m + 4`) lies strictly below `I.visBase`. -/
theorem csr_lt_visBase {a : ℕ} (ha : a < I.graph.n + 2 * I.graph.m + 4) : a < I.visBase := by
  unfold visBase; omega

/-- The visited array starts immediately after the `n`-word certificate table. -/
theorem distBase_add_n : I.distBase + I.graph.n = I.visBase := by
  unfold distBase visBase; omega

/-- The visited array starts immediately after the full encoded input (`addr 0` + input words). -/
theorem visBase_eq_encode_length_succ : I.visBase = I.encode.length + 1 := by
  rw [I.encode_length]; unfold visBase; omega

/-- The DFS stack starts immediately after the `n`-word visited array. -/
theorem stkBase_eq_visBase_add_n : I.stkBase = I.visBase + I.graph.n := by
  unfold visBase stkBase; omega

/-- Every certificate entry address lies strictly below `I.visBase`. -/
theorem distBase_add_lt_visBase {i : ℕ} (hi : i < I.graph.n) : I.distBase + i < I.visBase := by
  have := I.distBase_add_n; omega

/-- Every visited-flag address lies strictly below `I.stkBase`. -/
theorem visBase_add_lt_stkBase {i : ℕ} (hi : i < I.graph.n) : I.visBase + i < I.stkBase := by
  have := I.stkBase_eq_visBase_add_n; omega

/-- Linear word-size envelope covering input length, all input words, workspace addresses, and
signed additions `D[u] + l(u, v)` with the two overflow bits required by `Signed.exec_add`. -/
def wordBound : ℕ :=
  8 * (4 * I.graph.n + 2 * I.graph.m + I.graph.maxAbsWeight + I.maxAbsCert + 16)

/-- Any word width fitting the explicit linear envelope satisfies `Fits w I.wordBound`. -/
theorem fits_wordBound_of_le {w B : ℕ}
    (hB : 8 * (4 * I.graph.n + 2 * I.graph.m + I.graph.maxAbsWeight + I.maxAbsCert + 16) ≤ B)
    (hfit : Fits w B) : Fits w I.wordBound :=
  hfit.of_le (by unfold wordBound; exact hB)

/-- Any linear quantity up to `4 * n + 2 * m + 16` is bounded by `I.wordBound`. -/
theorem le_wordBound_linear {x : ℕ}
    (hx : x ≤ 4 * I.graph.n + 2 * I.graph.m + 16) : x ≤ I.wordBound := by
  unfold wordBound
  omega

/-- Any linear quantity up to `4 * n + 2 * m + 16` fits in `w`-bit words under
`Fits w I.wordBound`. -/
theorem fits_of_linear {w x : ℕ} (hfit : Fits w I.wordBound)
    (hx : x ≤ 4 * I.graph.n + 2 * I.graph.m + 16) : Fits w x :=
  hfit.of_le (I.le_wordBound_linear hx)

/-- Certificate-table addresses fit in `w`-bit words under `Fits w I.wordBound`. -/
theorem fits_distBase_add {w i : ℕ} (hfit : Fits w I.wordBound) (hi : i ≤ I.graph.n) :
    Fits w (I.distBase + i) :=
  I.fits_of_linear hfit (by unfold distBase; omega)

/-- Visited-array addresses fit in `w`-bit words under `Fits w I.wordBound`. -/
theorem fits_visBase_add {w i : ℕ} (hfit : Fits w I.wordBound) (hi : i ≤ I.graph.n) :
    Fits w (I.visBase + i) :=
  I.fits_of_linear hfit (by unfold visBase; omega)

/-- DFS-stack addresses fit in `w`-bit words under `Fits w I.wordBound`. -/
theorem fits_stkBase_add {w i : ℕ} (hfit : Fits w I.wordBound) (hi : i ≤ I.graph.n) :
    Fits w (I.stkBase + i) :=
  I.fits_of_linear hfit (by unfold stkBase; omega)

private theorem init_mem_graph {r : ℕ} {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a < I.distBase) :
    (Data.init I.encode : Data r).mem a = (Data.init I.graph.encode : Data r).mem a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [Data.init_mem_succ, Data.init_mem_succ, encode, List.getD_append]
  rw [I.graph.encode_length]
  unfold distBase at ha2
  omega

/-- Address `0` holds the total input length `2 * n + 2 * m + 3`. -/
theorem init_len {r : ℕ} :
    (Data.init I.encode : Data r).mem 0 = 2 * I.graph.n + 2 * I.graph.m + 3 := by
  rw [Data.init_mem_zero, I.encode_length]

/-- Address `1` holds `n`. -/
theorem init_n {r : ℕ} : (Data.init I.encode : Data r).mem 1 = I.graph.n := by
  rw [I.init_mem_graph (by omega) (by unfold distBase; omega)]
  exact I.graph.init_n

/-- Address `2` holds `source`. -/
theorem init_source {r : ℕ} : (Data.init I.encode : Data r).mem 2 = I.graph.source := by
  rw [I.init_mem_graph (by omega) (by unfold distBase; omega)]
  exact I.graph.init_source

/-- Address `3 + u` holds `offset u` for `u ≤ n`. -/
theorem init_offset {r : ℕ} {u : ℕ} (hu : u ≤ I.graph.n) :
    (Data.init I.encode : Data r).mem (3 + u) = I.graph.offset u := by
  rw [I.init_mem_graph (by omega) (by unfold distBase; omega)]
  exact I.graph.init_offset hu

/-- Edge target lookup in `Data.init I.encode`. -/
theorem init_target {r : ℕ} (u : Fin I.graph.n) {i : ℕ} (hi : i < (I.graph.adj u).length) :
    (Data.init I.encode : Data r).mem ((I.graph.n + 4) + 2 * (I.graph.offset u + i)) =
      ((I.graph.adj u)[i].1 : ℕ) := by
  have hlt := CSR.offset_add_lt_m I.graph.n I.graph.adj u hi
  rw [I.init_mem_graph (by omega) (by unfold distBase Instance.m Instance.offset at *; omega)]
  exact I.graph.init_target u hi

/-- Edge weight lookup in `Data.init I.encode`. -/
theorem init_weight {r : ℕ} (u : Fin I.graph.n) {i : ℕ} (hi : i < (I.graph.adj u).length) :
    (Data.init I.encode : Data r).mem ((I.graph.n + 4) + 2 * (I.graph.offset u + i) + 1) =
      Signed.encode (I.graph.adj u)[i].2 := by
  have hlt := CSR.offset_add_lt_m I.graph.n I.graph.adj u hi
  rw [I.init_mem_graph (by omega) (by unfold distBase Instance.m Instance.offset at *; omega)]
  exact I.graph.init_weight u hi

/-- Certificate lookup in `Data.init I.encode`: address `distBase + v` holds
`encodeDist (cert v)`. -/
theorem init_cert {r : ℕ} (v : Fin I.graph.n) :
    (Data.init I.encode : Data r).mem (I.distBase + v.val) = encodeDist (I.cert v) := by
  have heq : I.distBase + v.val = (I.graph.encode.length + v.val) + 1 := by
    rw [I.graph.encode_length]
    unfold distBase
    omega
  rw [heq, Data.init_mem_succ, encode, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp : v.val < (List.finRange I.graph.n).length),
    List.getElem_finRange]
  rfl

/-- Workspace memory at or past `visBase` is initially `0`. -/
theorem init_past {r : ℕ} {a : ℕ} (ha : I.visBase ≤ a) :
    (Data.init I.encode : Data r).mem a = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by unfold visBase at ha; omega : a ≠ 0)
  rw [Data.init_mem_succ, List.getD_eq_default]
  rw [I.encode_length]
  unfold visBase at ha
  omega

/-- Whenever `Fits w I.wordBound`, the encoded input fits in `w`-bit words. -/
theorem inputFits_encode {w : ℕ} (hfit : Fits w I.wordBound) : InputFits w I.encode := by
  refine ⟨by rw [I.encode_length]; exact I.fits_of_linear hfit (by omega), fun x hx => ?_⟩
  simp only [encode, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hx
  rcases hx with hgraph | ⟨v, rfl⟩
  · have hfg : InputFits w I.graph.encode := by
      refine CSR.inputFits_encode I.graph.n I.graph.source I.graph.adj Signed.encode
        (I.le_wordBound_linear (by change I.graph.n + 2 * I.graph.m + 3 ≤ _; omega))
        (fun u e he => ?_) hfit
      have hc := I.graph.natAbs_le_maxAbsWeight he
      have henc : Signed.encode e.2 ≤ 2 * I.graph.maxAbsWeight + 1 := by
        unfold Signed.encode; split_ifs <;> omega
      unfold wordBound
      omega
    exact hfg.2 x hgraph
  · cases hv : I.cert v with
    | top =>
      rw [encodeDist_top]
      exact hfit.of_le (by unfold wordBound; omega)
    | coe z =>
      rw [encodeDist_coe]
      have hz := I.natAbs_le_maxAbsCert hv
      have henc : Signed.encode z ≤ 2 * I.maxAbsCert + 1 := by
        unfold Signed.encode; split_ifs <;> omega
      exact hfit.of_le (by unfold wordBound; omega)

/-- Word-size headroom for signed additions `D[u] + l(u, v)` under `Fits w I.wordBound`. -/
theorem signed_fits_of_wordBound {w : ℕ} (hfit : Fits w I.wordBound) :
    2 ≤ w ∧ Fits w 3 ∧
      Cslib.GenericRAM.Signed.Fits (w - 2) ((I.graph.maxAbsWeight + I.maxAbsCert : ℕ) : ℤ) := by
  have h128 : 128 ≤ I.wordBound := by unfold wordBound; omega
  have hw128 : 128 < 2 ^ w := hfit.of_le h128
  have hw7 : 7 < w := by
    by_contra hle
    have hpow : 2 ^ w ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨by omega, hfit.of_le (by omega), ⟨by omega, ?_, ?_⟩⟩
  · have : (0 : ℤ) ≤ 2 ^ (w - 2 - 1) := by positivity
    omega
  · set B : ℕ := I.graph.maxAbsWeight + I.maxAbsCert
    have hB : 8 * (B + 1) ≤ I.wordBound := by
      unfold wordBound
      omega
    have hlt8 : 8 * (B + 1) < 2 ^ w := hfit.of_le hB
    have hpow : 2 ^ w = 8 * 2 ^ (w - 2 - 1) := by
      have hw_eq : w = (w - 2 - 1) + 3 := by omega
      conv_lhs => rw [hw_eq, pow_add]
      ring
    have hBlt : B < 2 ^ (w - 2 - 1) := by omega
    exact_mod_cast hBlt

end CertInstance

/-- The language of valid single-source shortest-path certificates: instances `(G, D)` where
`D v` equals the true shortest-path weight from `G.source` to `v` for every vertex `v`. -/
def validCertSet : Set CertInstance :=
  {I : CertInstance | ∀ v : Fin I.graph.n, IsShortestDist I.graph.adj I.graph.source v (I.cert v)}

/-- Membership characterization for `validCertSet`. -/
theorem mem_validCertSet_iff (I : CertInstance) :
    I ∈ validCertSet ↔
      ∀ v : Fin I.graph.n, IsShortestDist I.graph.adj I.graph.source v (I.cert v) := by
  rfl

/-- Characterization of `validCertSet` via `certify`. -/
theorem mem_validCertSet_iff_certify (I : CertInstance) :
    I ∈ validCertSet ↔ certify I.graph.adj (List.finRange I.graph.n) I.graph.source I.cert = true :=
  (certify_eq_true_iff_isShortestDist List.mem_finRange I.graph.source I.cert).symm

/-- Every certification instance admits a fitting word width satisfying `Fits w I.wordBound`. -/
theorem inputAdmissible_certInstance :
    InputAdmissible (fun _ (I : CertInstance) => I.encode) (fun I w => Fits w I.wordBound) := by
  intro I
  refine ⟨I.wordBound, Nat.lt_two_pow_self, I.inputFits_encode Nat.lt_two_pow_self⟩

end Papers.arxiv_2412_06121
