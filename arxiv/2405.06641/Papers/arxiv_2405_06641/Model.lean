module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Srivathsa Acharya, P. Vijay Kumar, and
Viveck R. Cadambe, "On Existence of Latency Optimal Uncoded Storage Schemes in Geo-Distributed
Data Storage Systems", arXiv:2405.06641 (v2), https://arxiv.org/abs/2405.06641v2. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# System Model, Linear Storage Codes, and Latency Bounds

Formalization of the system model, linear storage codes, file recovery latencies, per-node
worst-case and average latency lower bounds, and uncoded storage schemes from Section II and
Appendix A of Srivathsa Acharya, P. Vijay Kumar, and Viveck R. Cadambe, *On Existence of Latency
Optimal Uncoded Storage Schemes in Geo-Distributed Data Storage Systems* (`arXiv:2405.06641v2`).

## Main declarations

- `Papers.arxiv_2405_06641.StorageNetwork`: undirected weighted complete storage network of $n$
  server nodes with symmetric, nonnegative round-trip times (`rtt`) vanishing on the diagonal.
- `Papers.arxiv_2405_06641.StorageNetwork.sortedRTT`,
  `Papers.arxiv_2405_06641.StorageNetwork.monotone_sortedRTT`,
  `Papers.arxiv_2405_06641.StorageNetwork.lt_card_rtt_le_iff_sortedRTT_le`,
  `Papers.arxiv_2405_06641.StorageNetwork.sortedRTT_zero`,
  `Papers.arxiv_2405_06641.StorageNetwork.sum_sortedRTT_eq`,
  `Papers.arxiv_2405_06641.StorageNetwork.averageLatencyLowerBound`: sorted ascending round-trip
  times $\lambda_0^{(i)} \le \lambda_1^{(i)} \le \dots \le \lambda_{n-1}^{(i)}$ to node $i$ and
  the average latency lower bound $\frac{1}{kn} \sum_{i} \sum_{j < k} \lambda_j^{(i)}$.
- `Papers.arxiv_2405_06641.LinearStorageCode`,
  `Papers.arxiv_2405_06641.LinearStorageCode.encode`,
  `Papers.arxiv_2405_06641.LinearStorageCode.rank_genMatrix`,
  `Papers.arxiv_2405_06641.LinearStorageCode.CanDecodeFile`,
  `Papers.arxiv_2405_06641.LinearStorageCode.canDecodeFile_univ`,
  `Papers.arxiv_2405_06641.LinearStorageCode.card_le_card_of_canDecodeFile`: linear storage codes
  with sub-packetization $\alpha$ over a field $F$, encoding map $\underline{X}^T = \underline{W}^T
  G$ (`eq_coding_G`), full row rank $\mathrm{rank}(G) = k\alpha$, linear file decodability from a
  subset of nodes, and the dimension bound $|J| \le |S|$.
- `Papers.arxiv_2405_06641.StorageNetwork.accessibleNodes`,
  `Papers.arxiv_2405_06641.StorageNetwork.decodableThresholds`,
  `Papers.arxiv_2405_06641.StorageNetwork.fileLatency`,
  `Papers.arxiv_2405_06641.StorageNetwork.worstCaseLatency`,
  `Papers.arxiv_2405_06641.StorageNetwork.averageLatency`: accessible node set within wait-time
  $L$, file recovery latency $l_j^{(i)}$, per-node worst-case latency $L_{\max}^{(i)}(\mathcal{C})$
  (`def_wc_lat`), and average latency $L_{\mathrm{avg}}(\mathcal{C})$ (`def_avg_lat`).
- `Papers.arxiv_2405_06641.StorageNetwork.sortedRTT_le_worstCaseLatency`,
  `Papers.arxiv_2405_06641.StorageNetwork.sortedRTT_le_fileLatency_sort`,
  `Papers.arxiv_2405_06641.StorageNetwork.averageLatencyLowerBound_le_averageLatency`: per-node
  worst-case and average latency lower bounds (`prop:wc_bound`, `eq_wc_bound`, `eq_avg_bound`,
  `app:wc_bound`).
- `Papers.arxiv_2405_06641.UncodedScheme`, `Papers.arxiv_2405_06641.uncodedGenMatrix`,
  `Papers.arxiv_2405_06641.vecMul_injective_uncodedGenMatrix_iff`,
  `Papers.arxiv_2405_06641.UncodedScheme.toLinearStorageCode`,
  `Papers.arxiv_2405_06641.UncodedScheme.canDecodeFile_iff`,
  `Papers.arxiv_2405_06641.UncodedScheme.fileLatency_le_rtt`,
  `Papers.arxiv_2405_06641.UncodedScheme.exists_node_of_fileLatency`: uncoded placement schemes
  $\sigma : \mathcal{N} \to [k]$ as linear storage codes with $\alpha = 1$.

## Source correspondence

- **Section II**: `StorageNetwork`, `LinearStorageCode`,
  `LinearStorageCode.encode` (`\eqref{eq_coding_G}`), `LinearStorageCode.rank_genMatrix`,
  `UncodedScheme`, `UncodedScheme.toLinearStorageCode`.
- **Section II-A & Appendix A**:
  `StorageNetwork.fileLatency`, `StorageNetwork.worstCaseLatency` (`\eqref{def_wc_lat}`),
  `StorageNetwork.averageLatency` (`\eqref{def_avg_lat}`),
  `StorageNetwork.sortedRTT_le_worstCaseLatency` (`\eqref{eq_wc_bound}`),
  `StorageNetwork.averageLatencyLowerBound_le_averageLatency` (`\eqref{eq_avg_bound}`).

## Formalization notes

See `Papers/arxiv_2405_06641/README.md` (`## Formalization Notes`) for the 0-based vs. 1-based
indexing discrepancy in `\eqref{eq_avg_bound}` (`\sum_{j \in [k]} \lambda_j^{(i)}` vs.
`\sum_{j=0}^{k-1} \lambda_j^{(i)}`).
-/

public section

namespace Papers.arxiv_2405_06641

section Network

variable {n k α : ℕ}

/-- An undirected weighted complete data storage network on `n` server nodes with symmetric,
nonnegative round-trip times (`rtt`) vanishing on the diagonal. -/
@[ext]
structure StorageNetwork (n : ℕ) where
  /-- The round-trip time $\tau(i, j)$ between node $i$ and node $j$. -/
  rtt : Fin n → Fin n → ℝ
  /-- Round-trip time is symmetric: $\tau(i, j) = \tau(j, i)$. -/
  rtt_symm : ∀ i j : Fin n, rtt i j = rtt j i
  /-- Self round-trip time is zero: $\tau(i, i) = 0$. -/
  rtt_self : ∀ i : Fin n, rtt i i = 0
  /-- Round-trip times are nonnegative: $0 \le \tau(i, j)$. -/
  rtt_nonneg : ∀ i j : Fin n, 0 ≤ rtt i j

namespace StorageNetwork

@[simp, grind =]
theorem rtt_self_eq (G : StorageNetwork n) (i : Fin n) : G.rtt i i = 0 :=
  G.rtt_self i

/-- Round-trip time in a storage network is symmetric. -/
theorem rtt_comm (G : StorageNetwork n) (i j : Fin n) : G.rtt i j = G.rtt j i :=
  G.rtt_symm i j

/-- Round-trip time between any two nodes in a storage network is nonnegative. -/
theorem rtt_nonneg_apply (G : StorageNetwork n) (i j : Fin n) : 0 ≤ G.rtt i j :=
  G.rtt_nonneg i j

/-- The $m$-th smallest round-trip time $\lambda_m^{(i)}$ to node $i$ when the list of round-trip
times $(\tau(j, i) : j \in \mathcal{N})$ is sorted in ascending order. -/
noncomputable def sortedRTT (G : StorageNetwork n) (i : Fin n) (m : Fin n) : ℝ :=
  G.rtt (Tuple.sort (fun j ↦ G.rtt j i) m) i

/-- Definitional expansion of `sortedRTT`. -/
theorem sortedRTT_def (G : StorageNetwork n) (i m : Fin n) :
    G.sortedRTT i m = G.rtt (Tuple.sort (fun j ↦ G.rtt j i) m) i := by
  rfl

/-- The sorted round-trip times $m \mapsto \lambda_m^{(i)}$ to node $i$ are monotone nondecreasing.
-/
theorem monotone_sortedRTT (G : StorageNetwork n) (i : Fin n) : Monotone (G.sortedRTT i) :=
  Tuple.monotone_sort (fun j ↦ G.rtt j i)

/-- Every sorted round-trip time $\lambda_m^{(i)}$ is nonnegative. -/
theorem sortedRTT_nonneg (G : StorageNetwork n) (i m : Fin n) : 0 ≤ G.sortedRTT i m :=
  G.rtt_nonneg _ _

/-- The index $m$ is strictly less than the number of nodes within round-trip time $L$ of node $i$
if and only if the $m$-th sorted round-trip time $\lambda_m^{(i)}$ is at most $L$. -/
theorem lt_card_rtt_le_iff_sortedRTT_le (G : StorageNetwork n) (i m : Fin n) (L : ℝ) :
    m.val < (Finset.univ.filter fun t : Fin n ↦ G.rtt t i ≤ L).card ↔ G.sortedRTT i m ≤ L := by
  have hcard :
      (Finset.univ.filter fun t : Fin n ↦ G.rtt t i ≤ L).card =
        (Finset.univ.filter fun m' : Fin n ↦ G.sortedRTT i m' ≤ L).card := by
    symm
    refine Finset.card_bij (fun m' _ ↦ Tuple.sort (fun j ↦ G.rtt j i) m') ?_ ?_ ?_
    · intro m' hm'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm' ⊢
      exact hm'
    · intro m₁ _ m₂ _ h
      exact (Tuple.sort (fun j ↦ G.rtt j i)).injective h
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨(Tuple.sort (fun j ↦ G.rtt j i)).symm t, ?_,
        (Tuple.sort (fun j ↦ G.rtt j i)).apply_symm_apply t⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [sortedRTT] using ht
  rw [hcard]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone (G.monotone_sortedRTT i)

@[simp, grind =]
theorem sortedRTT_zero (G : StorageNetwork n) (i m : Fin n) (hm : m.val = 0) :
    G.sortedRTT i m = 0 := by
  refine le_antisymm ?_ (G.sortedRTT_nonneg i m)
  rw [← G.lt_card_rtt_le_iff_sortedRTT_le i m 0, hm]
  exact Finset.card_pos.mpr ⟨i, by simp⟩

/-- The sum of the sorted round-trip times to node $i$ equals the sum of all round-trip times to
node $i$. -/
theorem sum_sortedRTT_eq (G : StorageNetwork n) (i : Fin n) :
    ∑ m : Fin n, G.sortedRTT i m = ∑ j : Fin n, G.rtt j i :=
  Equiv.Perm.sum_comp (Tuple.sort (fun j ↦ G.rtt j i)) Finset.univ (fun j ↦ G.rtt j i) (by simp)

/-- The information-theoretic average latency lower bound
$\frac{1}{kn} \sum_{i \in \mathcal{N}} \sum_{j = 0}^{k - 1} \lambda_j^{(i)}$ for storing $k \le n$
files on storage network $G$. -/
noncomputable def averageLatencyLowerBound (G : StorageNetwork n) (k : ℕ) (hkn : k ≤ n) : ℝ :=
  ((k : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin k, G.sortedRTT i (Fin.castLE hkn j)

/-- Definitional expansion of `averageLatencyLowerBound`. -/
theorem averageLatencyLowerBound_def (G : StorageNetwork n) (k : ℕ) (hkn : k ≤ n) :
    G.averageLatencyLowerBound k hkn =
      ((k : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin k, G.sortedRTT i (Fin.castLE hkn j) := by
  rfl

end StorageNetwork

end Network

section Code

/-- A linear storage code with $n$ nodes, $k$ information files, and sub-packetization $\alpha$
over a field $F$, specified by a full-row-rank $(k\alpha \times n\alpha)$ generator matrix $G$. -/
@[ext]
structure LinearStorageCode (n k α : ℕ) (F : Type*) [Field F] where
  /-- The $(k\alpha \times n\alpha)$ generator matrix $G$ of the storage code. -/
  genMatrix : Matrix (Fin k × Fin α) (Fin n × Fin α) F
  /-- The encoding linear map $\underline{W}^T \mapsto \underline{W}^T G$ is injective
  ($\mathrm{rank}(G) = k\alpha$). -/
  vecMul_injective : Function.Injective genMatrix.vecMul

variable {n k α : ℕ} {F : Type*} [Field F]

namespace LinearStorageCode

/-- The encoding map $\underline{X}^T = \underline{W}^T G$ mapping raw file sub-packets
$\underline{W} : \mathrm{Fin}\,k \times \mathrm{Fin}\,\alpha \to F$ to stored node sub-packets
$\underline{X} : \mathrm{Fin}\,n \times \mathrm{Fin}\,\alpha \to F$. -/
def encode (C : LinearStorageCode n k α F) (W : Fin k × Fin α → F) : Fin n × Fin α → F :=
  C.genMatrix.vecMul W

/-- Definitional expansion of `encode`. -/
theorem encode_def (C : LinearStorageCode n k α F) (W : Fin k × Fin α → F) :
    C.encode W = C.genMatrix.vecMul W := by
  rfl

@[simp, grind =]
theorem encode_apply (C : LinearStorageCode n k α F) (W : Fin k × Fin α → F)
    (x : Fin n × Fin α) : C.encode W x = C.genMatrix.vecMul W x := by
  rfl

/-- The encoding map of a linear storage code is injective. -/
theorem encode_injective (C : LinearStorageCode n k α F) : Function.Injective C.encode :=
  C.vecMul_injective

/-- A $(k\alpha \times n\alpha)$ matrix $G$ over a field $F$ has injective encoding map
$\underline{W} \mapsto \underline{W}^T G$ if and only if $\mathrm{rank}(G) = k\alpha$. -/
theorem vecMul_injective_iff_rank_eq (G : Matrix (Fin k × Fin α) (Fin n × Fin α) F) :
    Function.Injective G.vecMul ↔ G.rank = k * α := by
  have hrank : G.rank = Module.finrank F (LinearMap.range G.vecMulLinear) := by
    rw [← Matrix.rank_transpose, Matrix.rank]
    have hEq : G.transpose.mulVecLin = G.vecMulLinear := by
      ext v j
      simp
    rw [hEq]
  rw [hrank]
  have hker :
      Function.Injective G.vecMul ↔ LinearMap.ker G.vecMulLinear = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    rfl
  rw [hker]
  have hrn := LinearMap.finrank_range_add_finrank_ker G.vecMulLinear
  have hdom : Module.finrank F (Fin k × Fin α → F) = k * α := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [hdom] at hrn
  constructor
  · intro hbot
    rw [hbot, finrank_bot, add_zero] at hrn
    exact hrn
  · intro hEq
    have hker0 : Module.finrank F (LinearMap.ker G.vecMulLinear) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker0

/-- Every linear storage code has generator matrix of full row rank $\mathrm{rank}(G) = k\alpha$.
-/
theorem rank_genMatrix (C : LinearStorageCode n k α F) : C.genMatrix.rank = k * α :=
  (vecMul_injective_iff_rank_eq C.genMatrix).mp C.vecMul_injective

/-- File $W_j$ is linearly decodable from a subset $S \subseteq \mathcal{N}$ of storage nodes if
every sub-packet $W_{j,a}$ ($a \in \mathrm{Fin}\,\alpha$) can be recovered as a linear combination
of the sub-packets stored on nodes in $S$. -/
def CanDecodeFile (C : LinearStorageCode n k α F) (S : Finset (Fin n)) (j : Fin k) : Prop :=
  ∀ a : Fin α, ∃ r : Fin n × Fin α → F,
    (∀ t b, t ∉ S → r (t, b) = 0) ∧
      ∀ j' a', ∑ x : Fin n × Fin α, C.genMatrix (j', a') x * r x =
        if (j', a') = (j, a) then 1 else 0

/-- Definitional expansion of `CanDecodeFile`. -/
theorem canDecodeFile_def (C : LinearStorageCode n k α F) (S : Finset (Fin n)) (j : Fin k) :
    C.CanDecodeFile S j ↔
      ∀ a : Fin α, ∃ r : Fin n × Fin α → F,
        (∀ t b, t ∉ S → r (t, b) = 0) ∧
          ∀ j' a', ∑ x : Fin n × Fin α, C.genMatrix (j', a') x * r x =
            if (j', a') = (j, a) then 1 else 0 :=
  Iff.rfl

/-- Monotonicity of file decodability with respect to the set of contacted nodes. -/
theorem CanDecodeFile.mono {C : LinearStorageCode n k α F} {S T : Finset (Fin n)} (hST : S ⊆ T)
    {j : Fin k} (h : C.CanDecodeFile S j) : C.CanDecodeFile T j := by
  intro a
  obtain ⟨r, hrS, hrG⟩ := h a
  exact ⟨r, fun t b htT ↦ hrS t b (fun htS ↦ htT (hST htS)), hrG⟩

/-- Every file $W_j$ is decodable from the full set of all $n$ storage nodes. -/
theorem canDecodeFile_univ (C : LinearStorageCode n k α F) (j : Fin k) :
    C.CanDecodeFile Finset.univ j := by
  classical
  intro a
  let f : (Fin k × Fin α → F) →ₗ[F] (Fin n × Fin α → F) := C.genMatrix.vecMulLinear
  have hf_ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr C.vecMul_injective
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf_ker
  refine ⟨fun x ↦ g (Pi.single x 1) (j, a), fun _ _ ht ↦ (ht (Finset.mem_univ _)).elim, ?_⟩
  intro j' a'
  let e : Fin k × Fin α → F := Pi.single (j', a') 1
  have hfg : g (f e) (j, a) = e (j, a) := by
    have hcomp := LinearMap.congr_fun hg e
    exact congr_fun hcomp (j, a)
  have hf_expand :
      f e = ∑ x : Fin n × Fin α, C.genMatrix (j', a') x • (Pi.single x 1 : Fin n × Fin α → F) := by
    ext x
    simp [f, e, Matrix.vecMul, dotProduct, Pi.single_apply]
  have hmap :
      g (f e) (j, a) =
        ∑ x : Fin n × Fin α, C.genMatrix (j', a') x * g (Pi.single x 1) (j, a) := by
    rw [hf_expand, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [map_smul, smul_eq_mul]
  rw [← hmap, hfg]
  dsimp [e]
  simp [Pi.single_apply, eq_comm]

/-- If every file in $J \subseteq [k]$ is decodable from the node subset $S \subseteq \mathcal{N}$
under a linear storage code with positive sub-packetization $\alpha$, then $|J| \le |S|$. -/
theorem card_le_card_of_canDecodeFile [NeZero α] (C : LinearStorageCode n k α F)
    (S : Finset (Fin n)) (J : Finset (Fin k)) (hJ : ∀ j ∈ J, C.CanDecodeFile S j) :
    J.card ≤ S.card := by
  classical
  let Sα : Finset (Fin n × Fin α) := S ×ˢ Finset.univ
  let Jα : Finset (Fin k × Fin α) := J ×ˢ Finset.univ
  let φ : (↥Sα → F) →ₗ[F] (↥Jα → F) :=
    { toFun := fun v p ↦ ∑ x : ↥Sα, C.genMatrix p.1 x.1 * v x
      map_add' := fun v w ↦ by
        ext p
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext p
        simp [Finset.mul_sum, mul_left_comm] }
  have hsingle : ∀ p : ↥Jα, (Pi.single p 1 : ↥Jα → F) ∈ LinearMap.range φ := by
    rintro ⟨⟨j, a⟩, hp⟩
    have hj : j ∈ J := (Finset.mem_product.mp hp).1
    obtain ⟨r, hrS, hrG⟩ := hJ j hj a
    let e : ↥Jα → F := Pi.single ⟨(j, a), hp⟩ 1
    refine ⟨fun x ↦ r x.1, ?_⟩
    ext ⟨⟨j', a'⟩, hq⟩
    change ∑ x : ↥Sα, C.genMatrix (j', a') x.1 * r x.1 = e ⟨(j', a'), hq⟩
    rw [Finset.sum_coe_sort Sα (fun x ↦ C.genMatrix (j', a') x * r x)]
    have hsum_eq :
        ∑ x ∈ Sα, C.genMatrix (j', a') x * r x =
          ∑ x : Fin n × Fin α, C.genMatrix (j', a') x * r x := by
      refine Finset.sum_subset (Finset.subset_univ Sα) fun x _ hx ↦ ?_
      have hxS : x.1 ∉ S := fun h1 ↦ hx (Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩)
      rw [hrS x.1 x.2 hxS, mul_zero]
    rw [hsum_eq, hrG j' a']
    dsimp [e]
    simp [Pi.single_apply, Subtype.ext_iff, eq_comm]
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [← Finset.univ_sum_single y]
    refine Submodule.sum_mem (LinearMap.range φ) fun p _ ↦ ?_
    have hsmul : y p • (Pi.single p 1 : ↥Jα → F) = Pi.single p (y p) := by
      ext q
      simp [Pi.single_apply]
    rw [← hsmul]
    exact Submodule.smul_mem (LinearMap.range φ) (y p) (hsingle p)
  have hrank : Module.finrank F (↥Jα → F) ≤ Module.finrank F (↥Sα → F) := by
    calc
      Module.finrank F (↥Jα → F) = Module.finrank F (⊤ : Submodule F (↥Jα → F)) :=
        (finrank_top F (↥Jα → F)).symm
      _ = Module.finrank F (LinearMap.range φ) := by rw [hrange]
      _ ≤ Module.finrank F (↥Sα → F) := LinearMap.finrank_range_le φ
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hrank
  have hcard : J.card * α ≤ S.card * α := by
    simpa [Sα, Jα, Finset.card_product] using hrank
  exact Nat.le_of_mul_le_mul_right hcard (NeZero.pos α)

end LinearStorageCode

end Code

section Latency

variable {n k α : ℕ} {F : Type*} [Field F]

namespace StorageNetwork

/-- The subset of storage nodes accessible by node $i$ within wait-time $L$, i.e.,
$\{t \in \mathcal{N} : \tau(t, i) \le L\}$. -/
noncomputable def accessibleNodes (G : StorageNetwork n) (i : Fin n) (L : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun t : Fin n ↦ G.rtt t i ≤ L

@[simp, grind =]
theorem mem_accessibleNodes (G : StorageNetwork n) (i t : Fin n) (L : ℝ) :
    t ∈ G.accessibleNodes i L ↔ G.rtt t i ≤ L := by
  simp [accessibleNodes]

/-- Increasing the wait-time threshold $L$ enlarges the set of accessible nodes. -/
theorem accessibleNodes_mono (G : StorageNetwork n) (i : Fin n) {L₁ L₂ : ℝ} (h : L₁ ≤ L₂) :
    G.accessibleNodes i L₁ ⊆ G.accessibleNodes i L₂ := by
  intro t ht
  rw [mem_accessibleNodes] at ht ⊢
  exact le_trans ht h

/-- The finite set of candidate wait-time thresholds $L \in \{0\} \cup \{\tau(t, i) : t \in
\mathcal{N}\}$ at which node $i$ can decode file $W_j$. -/
noncomputable def decodableThresholds (G : StorageNetwork n) (C : LinearStorageCode n k α F)
    (i : Fin n) (j : Fin k) : Finset ℝ := by
  classical
  exact (insert 0 (Finset.univ.image fun t : Fin n ↦ G.rtt t i)).filter fun L ↦
    C.CanDecodeFile (G.accessibleNodes i L) j

@[simp, grind =]
theorem mem_decodableThresholds (G : StorageNetwork n) (C : LinearStorageCode n k α F)
    (i : Fin n) (j : Fin k) (L : ℝ) :
    L ∈ G.decodableThresholds C i j ↔
      (L = 0 ∨ ∃ t : Fin n, G.rtt t i = L) ∧ C.CanDecodeFile (G.accessibleNodes i L) j := by
  classical
  simp [decodableThresholds]

/-- The set of decodable wait-time thresholds for file $W_j$ at node $i$ is nonempty. -/
theorem decodableThresholds_nonempty (G : StorageNetwork n) (C : LinearStorageCode n k α F)
    (i : Fin n) (j : Fin k) : (G.decodableThresholds C i j).Nonempty := by
  classical
  let S₀ : Finset ℝ := insert 0 (Finset.univ.image fun t : Fin n ↦ G.rtt t i)
  have hS₀ : S₀.Nonempty := Finset.insert_nonempty 0 _
  let Lmax : ℝ := S₀.max' hS₀
  refine ⟨Lmax, ?_⟩
  rw [decodableThresholds, Finset.mem_filter]
  refine ⟨Finset.max'_mem S₀ hS₀, ?_⟩
  have huniv : G.accessibleNodes i Lmax = Finset.univ := by
    ext t
    simp only [mem_accessibleNodes, Finset.mem_univ, iff_true]
    exact Finset.le_max' S₀ (G.rtt t i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
  rw [huniv]
  exact C.canDecodeFile_univ j

/-- The latency $l_j^{(i)}$ incurred at node $i$ to decode file $W_j$, defined as the minimum
wait-time $L$ at which node $i$ can decode $W_j$ from nodes with round-trip time at most $L$. -/
noncomputable def fileLatency (G : StorageNetwork n) (C : LinearStorageCode n k α F)
    (i : Fin n) (j : Fin k) : ℝ :=
  (G.decodableThresholds C i j).min' (G.decodableThresholds_nonempty C i j)

/-- Definitional expansion of `fileLatency`. -/
theorem fileLatency_def (G : StorageNetwork n) (C : LinearStorageCode n k α F)
    (i : Fin n) (j : Fin k) :
    G.fileLatency C i j =
      (G.decodableThresholds C i j).min' (G.decodableThresholds_nonempty C i j) := by
  rfl

/-- File recovery latency $l_j^{(i)}$ is always nonnegative. -/
theorem fileLatency_nonneg (G : StorageNetwork n) (C : LinearStorageCode n k α F)
    (i : Fin n) (j : Fin k) : 0 ≤ G.fileLatency C i j := by
  have hmem : G.fileLatency C i j ∈ G.decodableThresholds C i j :=
    Finset.min'_mem (G.decodableThresholds C i j) (G.decodableThresholds_nonempty C i j)
  rw [mem_decodableThresholds] at hmem
  rcases hmem.1 with hzero | ⟨t, ht⟩
  · exact le_of_eq hzero.symm
  · rw [← ht]
    exact G.rtt_nonneg t i

/-- At wait-time $l_j^{(i)}$, node $i$ can decode file $W_j$ from its accessible nodes. -/
theorem canDecodeFile_accessibleNodes_fileLatency (G : StorageNetwork n)
    (C : LinearStorageCode n k α F) (i : Fin n) (j : Fin k) :
    C.CanDecodeFile (G.accessibleNodes i (G.fileLatency C i j)) j := by
  have hmem : G.fileLatency C i j ∈ G.decodableThresholds C i j :=
    Finset.min'_mem (G.decodableThresholds C i j) (G.decodableThresholds_nonempty C i j)
  exact ((G.mem_decodableThresholds C i j _).mp hmem).2

/-- If file $W_j$ is decodable from a node subset $S$ whose round-trip times to node $i$ are all at
most $L$ (with $L \ge 0$), then the file latency $l_j^{(i)}$ is at most $L$. -/
theorem fileLatency_le_of_canDecodeFile (G : StorageNetwork n) (C : LinearStorageCode n k α F)
    (i : Fin n) (j : Fin k) {S : Finset (Fin n)} {L : ℝ} (hL : 0 ≤ L)
    (hdec : C.CanDecodeFile S j) (hS : ∀ t ∈ S, G.rtt t i ≤ L) :
    G.fileLatency C i j ≤ L := by
  classical
  let T : Finset ℝ := insert 0 (S.image fun t : Fin n ↦ G.rtt t i)
  have hT : T.Nonempty := Finset.insert_nonempty 0 _
  let L' : ℝ := T.max' hT
  have hL'_mem : L' ∈ insert 0 (Finset.univ.image fun t : Fin n ↦ G.rtt t i) := by
    have hsub : T ⊆ insert 0 (Finset.univ.image fun t : Fin n ↦ G.rtt t i) :=
      Finset.insert_subset_insert 0 (Finset.image_subset_image (Finset.subset_univ S))
    exact hsub (Finset.max'_mem T hT)
  have hS_sub : S ⊆ G.accessibleNodes i L' := by
    intro t ht
    rw [mem_accessibleNodes]
    exact Finset.le_max' T (G.rtt t i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))
  have hL'_dec : L' ∈ G.decodableThresholds C i j := by
    rw [decodableThresholds, Finset.mem_filter]
    exact ⟨hL'_mem, hdec.mono hS_sub⟩
  have hmin : G.fileLatency C i j ≤ L' := Finset.min'_le _ L' hL'_dec
  have hmax : L' ≤ L := by
    refine Finset.max'_le T hT L fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | himg
    · exact hL
    · rcases Finset.mem_image.mp himg with ⟨t, ht, rfl⟩
      exact hS t ht
  exact le_trans hmin hmax

@[simp]
theorem fileLatency_le_iff (G : StorageNetwork n) (C : LinearStorageCode n k α F)
    (i : Fin n) (j : Fin k) {L : ℝ} (hL : 0 ≤ L) :
    G.fileLatency C i j ≤ L ↔ C.CanDecodeFile (G.accessibleNodes i L) j := by
  constructor
  · intro h
    exact (G.canDecodeFile_accessibleNodes_fileLatency C i j).mono (G.accessibleNodes_mono i h)
  · intro h
    exact G.fileLatency_le_of_canDecodeFile C i j hL h fun t ht ↦
      (G.mem_accessibleNodes i t L).mp ht

/-- The per-node worst-case latency $L_{\max}^{(i)}(\mathcal{C}) = \max_{j \in [k]} l_j^{(i)}$ of
code $\mathcal{C}$ at node $i$ (or $0$ when $k = 0$). -/
noncomputable def worstCaseLatency (G : StorageNetwork n) (C : LinearStorageCode n k α F)
    (i : Fin n) : ℝ :=
  if h : (Finset.univ : Finset (Fin k)).Nonempty then
    Finset.univ.sup' h (G.fileLatency C i)
  else
    0

/-- Definitional expansion of `worstCaseLatency`. -/
theorem worstCaseLatency_def (G : StorageNetwork n) (C : LinearStorageCode n k α F) (i : Fin n) :
    G.worstCaseLatency C i =
      if h : (Finset.univ : Finset (Fin k)).Nonempty then
        Finset.univ.sup' h (G.fileLatency C i)
      else
        0 := by
  rfl

/-- The recovery latency of every file $W_j$ at node $i$ is bounded above by the per-node
worst-case latency $L_{\max}^{(i)}(\mathcal{C})$. -/
theorem fileLatency_le_worstCaseLatency (G : StorageNetwork n) (C : LinearStorageCode n k α F)
    (i : Fin n) (j : Fin k) : G.fileLatency C i j ≤ G.worstCaseLatency C i := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨j, Finset.mem_univ j⟩
  simp only [worstCaseLatency_def, hne, ↓reduceDIte]
  exact Finset.le_sup' (G.fileLatency C i) (Finset.mem_univ j)

/-- The per-node worst-case latency $L_{\max}^{(i)}(\mathcal{C})$ is nonnegative. -/
theorem worstCaseLatency_nonneg (G : StorageNetwork n) (C : LinearStorageCode n k α F)
    (i : Fin n) : 0 ≤ G.worstCaseLatency C i := by
  rw [worstCaseLatency_def]
  split_ifs with hne
  · obtain ⟨j, hj⟩ := hne
    exact le_trans (G.fileLatency_nonneg C i j) (Finset.le_sup' (G.fileLatency C i) hj)
  · exact le_rfl

@[simp]
theorem worstCaseLatency_le_iff [NeZero k] (G : StorageNetwork n) (C : LinearStorageCode n k α F)
    (i : Fin n) {L : ℝ} :
    G.worstCaseLatency C i ≤ L ↔ ∀ j : Fin k, G.fileLatency C i j ≤ L := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty
  simp [worstCaseLatency_def, hne]

/-- The average latency $L_{\mathrm{avg}}(\mathcal{C}) = \frac{1}{kn} \sum_{i \in \mathcal{N}}
\sum_{j \in [k]} l_j^{(i)}$ of code $\mathcal{C}$ across all nodes and files. -/
noncomputable def averageLatency (G : StorageNetwork n) (C : LinearStorageCode n k α F) : ℝ :=
  ((k : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin k, G.fileLatency C i j

/-- Definitional expansion of `averageLatency`. -/
theorem averageLatency_def (G : StorageNetwork n) (C : LinearStorageCode n k α F) :
    G.averageLatency C =
      ((k : ℝ) * (n : ℝ))⁻¹ * ∑ i : Fin n, ∑ j : Fin k, G.fileLatency C i j := by
  rfl

/-- For any linear storage code with positive sub-packetization $\alpha$ and $k \le n$, the $m$-th
smallest file recovery latency at node $i$ is at least the $m$-th smallest round-trip time
$\lambda_m^{(i)}$ to node $i$. -/
theorem sortedRTT_le_fileLatency_sort [NeZero α] (G : StorageNetwork n)
    (C : LinearStorageCode n k α F) (i : Fin n) (hkn : k ≤ n) (m : Fin k) :
    G.sortedRTT i (Fin.castLE hkn m) ≤
      G.fileLatency C i (Tuple.sort (G.fileLatency C i) m) := by
  classical
  let σ : Equiv.Perm (Fin k) := Tuple.sort (G.fileLatency C i)
  let L : ℝ := G.fileLatency C i (σ m)
  rw [← G.lt_card_rtt_le_iff_sortedRTT_le i (Fin.castLE hkn m) L]
  change m.val < (G.accessibleNodes i L).card
  let J : Finset (Fin k) := (Finset.Iic m).image σ
  have hJ_card : J.card = m.val + 1 := by
    rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic]
  have hJ_dec : ∀ j ∈ J, C.CanDecodeFile (G.accessibleNodes i L) j := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨m', hm', rfl⟩
    rw [← G.fileLatency_le_iff C i (σ m') (G.fileLatency_nonneg C i (σ m))]
    exact Tuple.monotone_sort (G.fileLatency C i) (Finset.mem_Iic.mp hm')
  have hle : J.card ≤ (G.accessibleNodes i L).card :=
    C.card_le_card_of_canDecodeFile (G.accessibleNodes i L) J hJ_dec
  omega

/-- Proposition 1 (worst-case bound): for any linear storage code with positive sub-packetization
$\alpha$ and $0 < k \le n$, the per-node worst-case latency at node $i$ is lower-bounded by
$\lambda_{k-1}^{(i)}$. -/
theorem sortedRTT_le_worstCaseLatency [NeZero α] (G : StorageNetwork n)
    (C : LinearStorageCode n k α F) (i : Fin n) (hk : 0 < k) (hkn : k ≤ n) :
    G.sortedRTT i ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk Nat.one_pos) hkn⟩ ≤
      G.worstCaseLatency C i := by
  let m : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  exact le_trans (G.sortedRTT_le_fileLatency_sort C i hkn m)
    (G.fileLatency_le_worstCaseLatency C i (Tuple.sort (G.fileLatency C i) m))

/-- Proposition 1 (average bound): for any linear storage code with positive sub-packetization
$\alpha$ and $k \le n$, the average latency $L_{\mathrm{avg}}(\mathcal{C})$ is lower-bounded by
$\frac{1}{kn} \sum_{i \in \mathcal{N}} \sum_{j = 0}^{k - 1} \lambda_j^{(i)}$. -/
theorem averageLatencyLowerBound_le_averageLatency [NeZero α] (G : StorageNetwork n)
    (C : LinearStorageCode n k α F) (hkn : k ≤ n) :
    G.averageLatencyLowerBound k hkn ≤ G.averageLatency C := by
  rw [averageLatencyLowerBound_def, averageLatency_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    ∑ m : Fin k, G.sortedRTT i (Fin.castLE hkn m) ≤
        ∑ m : Fin k, G.fileLatency C i (Tuple.sort (G.fileLatency C i) m) :=
      Finset.sum_le_sum fun m _ ↦ G.sortedRTT_le_fileLatency_sort C i hkn m
    _ = ∑ j : Fin k, G.fileLatency C i j :=
      Equiv.Perm.sum_comp (Tuple.sort (G.fileLatency C i)) Finset.univ (G.fileLatency C i) (by simp)

end StorageNetwork

end Latency

section Uncoded

variable {n k : ℕ}

/-- An uncoded storage scheme $\sigma : \mathcal{N} \to [k]$ assigning each node $t \in \mathcal{N}$
the index $\sigma(t) \in [k]$ of the raw information file stored at $t$. -/
abbrev UncodedScheme (n k : ℕ) := Fin n → Fin k

/-- The $(k \times n)$ generator matrix (with sub-packetization $\alpha = 1$) of an uncoded storage
scheme $\sigma : \mathcal{N} \to [k]$, whose $(j, t)$-entry is $1$ if $\sigma(t) = j$ and $0$
otherwise. -/
def uncodedGenMatrix (F : Type*) [Zero F] [One F] (σ : UncodedScheme n k) :
    Matrix (Fin k × Fin 1) (Fin n × Fin 1) F :=
  Matrix.of fun (j, _) (t, _) ↦ if σ t = j then (1 : F) else (0 : F)

/-- Definitional expansion of `uncodedGenMatrix`. -/
theorem uncodedGenMatrix_def (F : Type*) [Zero F] [One F] (σ : UncodedScheme n k) :
    uncodedGenMatrix F σ =
      Matrix.of fun (j, _) (t, _) ↦ if σ t = j then (1 : F) else (0 : F) := by
  rfl

@[simp, grind =]
theorem uncodedGenMatrix_apply (F : Type*) [Zero F] [One F] (σ : UncodedScheme n k)
    (j : Fin k) (a : Fin 1) (t : Fin n) (b : Fin 1) :
    uncodedGenMatrix F σ (j, a) (t, b) = if σ t = j then (1 : F) else (0 : F) := by
  rfl

/-- An uncoded generator matrix has injective encoding map (full row rank $k$) if and only if
every file index $j \in \mathrm{Fin}\,k$ is placed on at least one node. -/
theorem vecMul_injective_uncodedGenMatrix_iff (F : Type*) [Field F] (σ : UncodedScheme n k) :
    Function.Injective (uncodedGenMatrix F σ).vecMul ↔ Function.Surjective σ := by
  constructor
  · intro hinj j
    by_contra hnot
    push Not at hnot
    have hEq : (uncodedGenMatrix F σ).vecMul (Pi.single (j, (0 : Fin 1)) 1) =
        (uncodedGenMatrix F σ).vecMul 0 := by
      ext ⟨t, b⟩
      have hb : b = 0 := Subsingleton.elim b 0
      subst hb
      simp [Matrix.vecMul, dotProduct, Pi.single_apply, hnot t]
    have hzero := hinj hEq
    have h10 : (1 : F) = 0 := by
      simpa [Pi.single_apply] using congr_fun hzero (j, (0 : Fin 1))
    exact one_ne_zero h10
  · intro hσ W₁ W₂ hW
    ext ⟨j, a⟩
    obtain ⟨t, rfl⟩ := hσ j
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    have h₁ : (uncodedGenMatrix F σ).vecMul W₁ (t, 0) = W₁ (σ t, 0) := by
      simp [Matrix.vecMul, dotProduct, uncodedGenMatrix, Fintype.sum_prod_type]
    have h₂ : (uncodedGenMatrix F σ).vecMul W₂ (t, 0) = W₂ (σ t, 0) := by
      simp [Matrix.vecMul, dotProduct, uncodedGenMatrix, Fintype.sum_prod_type]
    rw [← h₁, ← h₂]
    exact congr_fun hW (t, 0)

/-- A surjective uncoded storage scheme $\sigma : \mathcal{N} \to [k]$ induces a valid linear
storage code with sub-packetization $\alpha = 1$. -/
def UncodedScheme.toLinearStorageCode (F : Type*) [Field F] (σ : UncodedScheme n k)
    (hσ : Function.Surjective σ) : LinearStorageCode n k 1 F where
  genMatrix := uncodedGenMatrix F σ
  vecMul_injective := (vecMul_injective_uncodedGenMatrix_iff F σ).mpr hσ

@[simp, grind =]
theorem UncodedScheme.toLinearStorageCode_genMatrix (F : Type*) [Field F] (σ : UncodedScheme n k)
    (hσ : Function.Surjective σ) :
    (σ.toLinearStorageCode F hσ).genMatrix = uncodedGenMatrix F σ := by
  rfl

@[simp]
theorem UncodedScheme.canDecodeFile_iff (F : Type*) [Field F] (σ : UncodedScheme n k)
    (hσ : Function.Surjective σ) (S : Finset (Fin n)) (j : Fin k) :
    (σ.toLinearStorageCode F hσ).CanDecodeFile S j ↔ ∃ t ∈ S, σ t = j := by
  classical
  constructor
  · intro h
    obtain ⟨r, hrS, hrG⟩ := h 0
    have hsum := hrG j 0
    simp only [toLinearStorageCode_genMatrix, uncodedGenMatrix_apply, ↓reduceIte,
      Fintype.sum_prod_type, Fin.sum_univ_one] at hsum
    by_contra! hno
    have hzero : ∑ t : Fin n, (if σ t = j then (1 : F) else 0) * r (t, 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases ht : t ∈ S
      · simp [hno t ht]
      · simp [hrS t 0 ht]
    rw [hzero] at hsum
    exact zero_ne_one hsum
  · rintro ⟨t₀, ht₀S, hσt₀⟩ a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    refine ⟨fun x ↦ if x.1 = t₀ then 1 else 0, ?_, ?_⟩
    · intro t b htS
      have hne : t ≠ t₀ := fun h ↦ htS (h ▸ ht₀S)
      simp [hne]
    · intro j' a'
      have ha' : a' = 0 := Subsingleton.elim a' 0
      subst ha'
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_one, toLinearStorageCode_genMatrix, uncodedGenMatrix_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hσt₀, Prod.mk.injEq,
        and_true]
      by_cases h : j' = j
      · subst h
        simp
      · have h' : j ≠ j' := Ne.symm h
        simp [h, h']

/-- Under an uncoded storage scheme $\sigma$, the latency at node $i$ to recover the file
$W_{\sigma(t)}$ stored at node $t$ is at most the round-trip time $\tau(t, i)$. -/
theorem UncodedScheme.fileLatency_le_rtt (F : Type*) [Field F] {σ : UncodedScheme n k}
    (hσ : Function.Surjective σ) (G : StorageNetwork n) (i t : Fin n) :
    G.fileLatency (σ.toLinearStorageCode F hσ) i (σ t) ≤ G.rtt t i := by
  rw [G.fileLatency_le_iff _ i (σ t) (G.rtt_nonneg t i), UncodedScheme.canDecodeFile_iff]
  exact ⟨t, (G.mem_accessibleNodes i t (G.rtt t i)).mpr le_rfl, rfl⟩

/-- Under a surjective uncoded storage scheme $\sigma$, for every node $i$ and file $j$ there is a
node $t$ storing file $j$ whose round-trip time $\tau(t, i)$ equals the file latency $l_j^{(i)}$. -/
theorem UncodedScheme.exists_node_of_fileLatency (F : Type*) [Field F] {σ : UncodedScheme n k}
    (hσ : Function.Surjective σ) (G : StorageNetwork n) (i : Fin n) (j : Fin k) :
    ∃ t : Fin n, σ t = j ∧ G.rtt t i = G.fileLatency (σ.toLinearStorageCode F hσ) i j := by
  have hdec := G.canDecodeFile_accessibleNodes_fileLatency (σ.toLinearStorageCode F hσ) i j
  rw [UncodedScheme.canDecodeFile_iff] at hdec
  rcases hdec with ⟨t, ht, hσt⟩
  refine ⟨t, hσt, le_antisymm ((G.mem_accessibleNodes i t _).mp ht) ?_⟩
  rw [← hσt]
  exact UncodedScheme.fileLatency_le_rtt F hσ G i t

end Uncoded

end Papers.arxiv_2405_06641
