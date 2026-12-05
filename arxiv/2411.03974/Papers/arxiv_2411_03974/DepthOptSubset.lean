module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonjun Lee, Hyukjoon Kwon, Gil Young Cho,
   "Fast pseudothermalization", arXiv:2411.03974, https://arxiv.org/abs/2411.03974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Papers.arxiv_2411_03974.CircuitCoupling
public import Papers.arxiv_2411_03974.ConjunctionRank
public import Papers.arxiv_2411_03974.Defs
public import Papers.arxiv_2411_03974.RankNegligibility
public import Papers.arxiv_2411_03974.SubsetThermalization
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-Optimized Subset Thermalization: Algorithms 3–4 and Theorems 3–4 (`arXiv:2411.03974`)

This module formalizes the depth-optimized parallel bit thermalizer (Section III, Algorithms 3–4
and Theorems 3–4 of *Fast pseudothermalization*):

* **Algorithm 3 (`prmcPMF`) & Algorithm 4 (`depthOptCircPermPMF`, `depthOptTCopyPMF`)**:
  Depth-optimized parallel bit thermalizer with exact `DisjointLayer` parallelism, exact
  `stage1Schedule` (`\le 2 m \lceil \log_2 n \rceil`) and `stage2Chunks` (`\le 2 m`) bounds, and
  master finite-sample coupling `depthOptTCopyPMF_closeTo_distinct`.
* **Theorem 3 (`thm_CCX_low_depth_randomization`, `main.tex:321-328`)**: `m = 2`, CCX depth
  `O(\alpha t \log n)`.
* **Theorem 4 (`thm_MCX_low_depth_randomization`, `main.tex:330-343`)**:
  `m = \lceil \log_2 t \rceil`, CCX depth `O(\alpha t (\log n) (\log t)^2)`.
-/

public section

namespace Papers.arxiv_2411_03974

open scoped BigOperators NNReal ENNReal
open Filter Cslib.Probability

/-! ### Algorithm 3 (`pRMC`) and Circuit-Permutation Composition -/

/-- **Algorithm 3 (`pRMC`, `main.tex:259-272`)**: draws a uniform parallel layer of `p` disjoint
`m`-qubit signed control conditions on `s` qubits (`p * m ≤ s`) together with a uniform target
mask in `{0,1}^d`. -/
noncomputable def prmcPMF {s d p m : ℕ} (hpm : p * m ≤ s) :
    PMF (ParallelControlLayer s p m × (Fin d → Bool)) :=
  (parallelLayerPMF hpm).bind fun L => (PMF.uniformOfFintype (Fin d → Bool)).map fun T => (L, T)

/-- Joint distribution of a `prmcBlockCircuit` and its induced basis-state permutation. -/
noncomputable def prmcBlockCircPermPMF {n s d p m : ℕ} (M : ℕ) (hpm : p * m ≤ s) (hd : d ≤ p)
    (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b) :
    PMF (LayeredCircuit n × Equiv.Perm (Fin n → Bool)) :=
  (prmcLayersPMF hpm M).bind fun Ls =>
    (PMF.uniformOfFintype (Fin M → Fin d → Bool)).map fun Ts =>
      (prmcBlockCircuit ctrl tgt hdisj hd Ls Ts,
       blockUpdatePerm ctrl tgt hdisj
         (fun j r => (Ls r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩) Ts)

/-- Sequential composition of two randomized circuit-permutation distributions. -/
noncomputable def composeCircPerm {n : ℕ}
    (μ₁ μ₂ : PMF (LayeredCircuit n × Equiv.Perm (Fin n → Bool))) :
    PMF (LayeredCircuit n × Equiv.Perm (Fin n → Bool)) :=
  μ₁.bind fun p₁ => μ₂.map fun p₂ => (p₁.1 ++ p₂.1, p₁.2.trans p₂.2)

private theorem prmcBlockCircPermPMF_support {n s d p m : ℕ} (M : ℕ) (hpm : p * m ≤ s) (hd : d ≤ p)
    (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b)
    {C : LayeredCircuit n} {π : Equiv.Perm (Fin n → Bool)}
    (hmem : (C, π) ∈ (prmcBlockCircPermPMF M hpm hd ctrl tgt hdisj).support) :
    (∀ x, C.toCircuit.eval (Cslib.Quantum.ket x) = Cslib.Quantum.ket (π x)) ∧
      C.depth = M ∧ C.ccxDepth ≤ M * max 1 (m - 1) := by
  rw [prmcBlockCircPermPMF, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨Ls, _, hmem2⟩
  rw [PMF.mem_support_map_iff] at hmem2
  rcases hmem2 with ⟨Ts, _, heq⟩
  injection heq with hC hπ
  rw [← hC, ← hπ]
  exact ⟨prmcBlockCircuit_eval_ket ctrl tgt hdisj hd Ls Ts,
    prmcBlockCircuit_depth ctrl tgt hdisj hd Ls Ts,
    prmcBlockCircuit_ccxDepth_le ctrl tgt hdisj hd Ls Ts⟩

private theorem composeCircPerm_support {n : ℕ}
    {μ₁ μ₂ : PMF (LayeredCircuit n × Equiv.Perm (Fin n → Bool))}
    {d₁ d₂ c₁ c₂ : ℕ}
    (h₁ : ∀ p ∈ μ₁.support,
      (∀ x, p.1.toCircuit.eval (Cslib.Quantum.ket x) = Cslib.Quantum.ket (p.2 x)) ∧
        p.1.depth ≤ d₁ ∧ p.1.ccxDepth ≤ c₁)
    (h₂ : ∀ p ∈ μ₂.support,
      (∀ x, p.1.toCircuit.eval (Cslib.Quantum.ket x) = Cslib.Quantum.ket (p.2 x)) ∧
        p.1.depth ≤ d₂ ∧ p.1.ccxDepth ≤ c₂) :
    ∀ p ∈ (composeCircPerm μ₁ μ₂).support,
      (∀ x, p.1.toCircuit.eval (Cslib.Quantum.ket x) = Cslib.Quantum.ket (p.2 x)) ∧
        p.1.depth ≤ d₁ + d₂ ∧ p.1.ccxDepth ≤ c₁ + c₂ := by
  intro p hp
  rw [composeCircPerm, PMF.mem_support_bind_iff] at hp
  rcases hp with ⟨p₁, hp₁, hp₂⟩
  rw [PMF.mem_support_map_iff] at hp₂
  rcases hp₂ with ⟨p₂, hp₂, rfl⟩
  rcases h₁ p₁ hp₁ with ⟨he1, hd1, hc1⟩
  rcases h₂ p₂ hp₂ with ⟨he2, hd2, hc2⟩
  refine ⟨fun x => ?_, by rw [LayeredCircuit.depth_append]; omega,
    by rw [LayeredCircuit.ccxDepth_append]; omega⟩
  rw [LayeredCircuit.toCircuit_append, Cslib.Quantum.Circuit.eval_append, he1 x, he2 (p₁.2 x)]
  rfl

private theorem bind_composeCircPerm_tCopy {n t : ℕ} (μ_in : PMF (Fin t → Fin n → Bool))
    (μ₁ μ₂ : PMF (LayeredCircuit n × Equiv.Perm (Fin n → Bool))) :
    (μ_in.bind fun xs => (composeCircPerm μ₁ μ₂).map fun p i => p.2 (xs i)) =
      (μ_in.bind fun xs => μ₁.map fun p₁ i => p₁.2 (xs i)).bind fun ys =>
        μ₂.map fun p₂ i => p₂.2 (ys i) := by
  simp only [composeCircPerm, PMF.map_bind, PMF.map_comp, PMF.bind_bind]
  refine congrArg (PMF.bind μ_in) (funext fun xs => ?_)
  rw [PMF.bind_map]
  rfl

/-! ### Stage-1 Expansion Schedule and Stage-2 Chunk Schedule -/

/-- Stage-1 parallel expansion schedule for **Algorithm 4** (`s ← s + min ⌊s/m⌋ (n - s)`). -/
def stage1Schedule (n m : ℕ) (hm : 0 < m) (s : ℕ) : List (ℕ × ℕ) :=
  if s < n ∧ m ≤ s then
    let d := min (s / m) (n - s)
    (s, d) :: stage1Schedule n m hm (s + d)
  else []
termination_by n - s
decreasing_by
  have hd : 0 < min (s / m) (n - s) := lt_min (Nat.div_pos (by omega) hm) (by omega)
  omega

private theorem stage1Schedule_advance (n m : ℕ) (hm : 0 < m) :
    ∀ (j s : ℕ), m ≤ s →
      (stage1Schedule n m hm s).length ≤ j ∨
        ∃ s', s + j * (s / m) ≤ s' ∧ m ≤ s' ∧
          (stage1Schedule n m hm s).length = j + (stage1Schedule n m hm s').length := by
  intro j
  induction j with
  | zero =>
    intro s hs
    right; exact ⟨s, by simp, hs, by simp⟩
  | succ j ih =>
    intro s hs
    by_cases hsn : s < n
    · have hcond : s < n ∧ m ≤ s := ⟨hsn, hs⟩
      rw [stage1Schedule]
      simp only [hcond, and_self, ↓reduceIte, List.length_cons]
      set d := min (s / m) (n - s)
      by_cases hcap : s / m ≤ n - s
      · have hd_eq : d = s / m := min_eq_left hcap
        have hs1 : m ≤ s + d := Nat.le_add_right_of_le hs
        rcases ih (s + d) hs1 with hle | ⟨s', hs'1, hs'm, hlen⟩
        · left; omega
        · right
          have hdiv_mono : s / m ≤ (s + d) / m := Nat.div_le_div_right (Nat.le_add_right s d)
          have hmul_le : j * (s / m) ≤ j * ((s + d) / m) := Nat.mul_le_mul_left j hdiv_mono
          refine ⟨s', ?_, hs'm, by omega⟩
          calc
            s + (j + 1) * (s / m) = (s + s / m) + j * (s / m) := by ring
            _ = (s + d) + j * (s / m) := by rw [hd_eq]
            _ ≤ (s + d) + j * ((s + d) / m) := Nat.add_le_add_left hmul_le _
            _ ≤ s' := hs'1
      · have hd_eq : d = n - s := min_eq_right (by omega)
        have hdone : stage1Schedule n m hm (s + d) = [] := by
          rw [stage1Schedule]
          have hnot : ¬(s + d < n ∧ m ≤ s + d) := by omega
          simp [hnot]
        left; rw [hdone, List.length_nil]; omega
    · left
      rw [stage1Schedule]
      have hnot : ¬(s < n ∧ m ≤ s) := by omega
      simp [hnot]

private theorem stage1Schedule_length_le_mul (n m : ℕ) (hm : 0 < m) :
    ∀ (r s : ℕ), m ≤ s → n ≤ s * 2 ^ r → (stage1Schedule n m hm s).length ≤ 2 * m * r := by
  intro r
  induction r with
  | zero =>
    intro s hs hle
    rw [pow_zero, mul_one] at hle
    rw [stage1Schedule]
    have hnot : ¬(s < n ∧ m ≤ s) := by omega
    simp [hnot]
  | succ r ih =>
    intro s hs hle
    rcases stage1Schedule_advance n m hm (2 * m) s hs with hshort | ⟨s', hs', hs'm, hlen⟩
    · exact hshort.trans (by
        have h1 : 1 ≤ r + 1 := Nat.succ_pos r
        calc 2 * m = 2 * m * 1 := (mul_one _).symm
          _ ≤ 2 * m * (r + 1) := Nat.mul_le_mul_left _ h1)
    · have hdouble : 2 * s ≤ s' := by
        have hdiv := Nat.div_add_mod s m
        have hmod := Nat.mod_lt s hm
        have hq1 : 1 ≤ s / m := Nat.div_pos hs hm
        have h1 : s ≤ 2 * m * (s / m) := by nlinarith
        omega
      have hn_le : n ≤ s' * 2 ^ r := by
        calc
          n ≤ s * 2 ^ (r + 1) := hle
          _ = (2 * s) * 2 ^ r := by rw [pow_succ']; ring
          _ ≤ s' * 2 ^ r := Nat.mul_le_mul_right _ hdouble
      have hih := ih s' hs'm hn_le
      calc
        (stage1Schedule n m hm s).length = 2 * m + (stage1Schedule n m hm s').length := hlen
        _ ≤ 2 * m + 2 * m * r := Nat.add_le_add_left hih _
        _ = 2 * m * (r + 1) := by ring

/-- Stage-1 of **Algorithm 4** finishes in at most `2 * m * ⌈log_2 n⌉` parallel `pRMC` steps. -/
theorem stage1Schedule_length_le (n m s : ℕ) (hm : 0 < m) (hs : m ≤ s) :
    (stage1Schedule n m hm s).length ≤ 2 * m * Nat.clog 2 n := by
  refine stage1Schedule_length_le_mul n m hm (Nat.clog 2 n) s hs ?_
  have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have hs1 : 1 ≤ s := by omega
  calc
    n ≤ 1 * 2 ^ Nat.clog 2 n := by simpa using h1
    _ ≤ s * 2 ^ Nat.clog 2 n := Nat.mul_le_mul_right _ hs1

/-- Stage-2 chunk schedule for **Algorithm 4**: partitions `[pos, k)` into consecutive chunks of
size at most `p₂`. -/
def stage2Chunks (k p₂ : ℕ) (hp : 0 < p₂) (pos : ℕ) : List (ℕ × ℕ) :=
  if pos < k then
    let d := min p₂ (k - pos)
    (pos, d) :: stage2Chunks k p₂ hp (pos + d)
  else []
termination_by k - pos
decreasing_by
  have hd : 0 < min p₂ (k - pos) := lt_min hp (by omega)
  omega

/-- Stage-2 chunk count bound: if `k - pos ≤ q * p₂`, at most `q` chunks are needed. -/
theorem stage2Chunks_length_le (k p₂ : ℕ) (hp : 0 < p₂) :
    ∀ (q pos : ℕ), k - pos ≤ q * p₂ → (stage2Chunks k p₂ hp pos).length ≤ q := by
  intro q
  induction q with
  | zero =>
    intro pos hle
    rw [stage2Chunks]
    have hnot : ¬(pos < k) := by omega
    simp [hnot]
  | succ q ih =>
    intro pos hle
    by_cases hlt : pos < k
    · rw [stage2Chunks]
      simp only [hlt, ↓reduceIte, List.length_cons]
      set d := min p₂ (k - pos)
      by_cases hcap : p₂ ≤ k - pos
      · have hd : d = p₂ := min_eq_left hcap
        have hmul : (q + 1) * p₂ = q * p₂ + p₂ := by ring
        have hrem : k - (pos + d) ≤ q * p₂ := by omega
        have := ih (pos + d) hrem; omega
      · have hd : d = k - pos := min_eq_right (by omega)
        have hdone : stage2Chunks k p₂ hp (pos + d) = [] := by
          rw [stage2Chunks]
          have hnot : ¬(pos + d < k) := by omega
          simp [hnot]
        rw [hdone, List.length_nil]; omega
    · rw [stage2Chunks]
      simp [hlt]

/-! ### Algorithm 4 (`\label{alg:depth_opt}`, `main.tex:275-318`) -/

/-- Stage 1 of **Algorithm 4**: recursive parallel expansion of the thermalized prefix from `s` up
to `n`, returning the joint distribution over `(LayeredCircuit n, Equiv.Perm (Fin n → Bool))`. -/
noncomputable def depthOptStage1PMF (n m M : ℕ) (hm : 0 < m) (s : ℕ) :
    PMF (LayeredCircuit n × Equiv.Perm (Fin n → Bool)) :=
  if h : s < n ∧ m ≤ s then
    let p := s / m
    let d := min p (n - s)
    let hpm : p * m ≤ s := Nat.div_mul_le_self s m
    let hd : d ≤ p := min_le_left _ _
    let hsd : s + d ≤ n := by omega
    let hdisj : ∀ (a : Fin s) (b : Fin d),
        prefixEmb (by omega : s ≤ n) a ≠ intervalEmb s d hsd b := fun a b heq => by
      have hv := congrArg Fin.val heq
      simp at hv
      omega
    composeCircPerm
      (prmcBlockCircPermPMF M hpm hd (prefixEmb (by omega)) (intervalEmb s d hsd) hdisj)
      (depthOptStage1PMF n m M hm (s + d))
  else
    PMF.pure ([], Equiv.refl _)
termination_by n - s
decreasing_by
  have hd : 0 < min (s / m) (n - s) := lt_min (Nat.div_pos h.2 hm) (by omega)
  omega

/-- Stage 2 of **Algorithm 4**: recursive parallel thermalization of `[pos, k)` controlled on
`[k, n)` in chunks of size `⌊(n - k) / m⌋`. -/
noncomputable def depthOptStage2PMF (n k m M : ℕ) (hk : k ≤ n) (hm : 0 < m) (hmk : m ≤ n - k)
    (pos : ℕ) : PMF (LayeredCircuit n × Equiv.Perm (Fin n → Bool)) :=
  if h : pos < k then
    let p := (n - k) / m
    let d := min p (k - pos)
    let hpm : p * m ≤ n - k := Nat.div_mul_le_self (n - k) m
    let hd : d ≤ p := min_le_left _ _
    let hpd : pos + d ≤ n := by omega
    let hdisj : ∀ (a : Fin (n - k)) (b : Fin d),
        intervalEmb k (n - k) (by omega) a ≠ intervalEmb pos d hpd b := fun a b heq => by
      have hv := congrArg Fin.val heq
      simp at hv
      omega
    composeCircPerm
      (prmcBlockCircPermPMF M hpm hd (intervalEmb k (n - k) (by omega))
        (intervalEmb pos d hpd) hdisj)
      (depthOptStage2PMF n k m M hk hm hmk (pos + d))
  else
    PMF.pure ([], Equiv.refl _)
termination_by k - pos
decreasing_by
  have hp : 0 < (n - k) / m := Nat.div_pos hmk hm
  have hd : 0 < min ((n - k) / m) (k - pos) := lt_min hp (by omega)
  omega

/-- Full **Algorithm 4 (`\label{alg:depth_opt}`, `main.tex:275-318`)** joint distribution over
`(LayeredCircuit n, Equiv.Perm (Fin n → Bool))`. -/
noncomputable def depthOptCircPermPMF {n k m : ℕ} (M : ℕ) (hk : k ≤ n) (hm : 0 < m)
    (hmk : m ≤ n - k) : PMF (LayeredCircuit n × Equiv.Perm (Fin n → Bool)) :=
  composeCircPerm (depthOptStage1PMF n m M hm k) (depthOptStage2PMF n k m M hk hm hmk 0)

/-- Random basis-permutation distribution of **Algorithm 4**. -/
noncomputable def depthOptPermPMF {n k m : ℕ} (M : ℕ) (hk : k ≤ n) (hm : 0 < m)
    (hmk : m ≤ n - k) : PMF (Equiv.Perm (Fin n → Bool)) :=
  (depthOptCircPermPMF M hk hm hmk).map Prod.snd

/-- Distribution of `2^k`-subsets produced by **Algorithm 4**. -/
noncomputable def depthOptSubsetPMF {n k m : ℕ} (M : ℕ) (hk : k ≤ n) (hm : 0 < m)
    (hmk : m ≤ n - k) : PMF (SubsetSet n (2 ^ k)) :=
  permSubsetPMF hk (depthOptPermPMF M hk hm hmk)

/-- Output `t`-copy distribution of **Algorithm 4** acting on `t` distinct random copies of
`{0,1}^k × {0}^{n-k}`. -/
noncomputable def depthOptTCopyPMF {n k m t : ℕ} (M : ℕ) (hk : k ≤ n) (htk : t ≤ 2 ^ k)
    (hm : 0 < m) (hmk : m ≤ n - k) : PMF (Fin t → Fin n → Bool) :=
  permTCopyPMF hk htk (depthOptPermPMF M hk hm hmk)

theorem depthOptTCopyPMF_eq_bind {n k m t : ℕ} (M : ℕ) (hk : k ≤ n) (htk : t ≤ 2 ^ k)
    (hm : 0 < m) (hmk : m ≤ n - k) :
    depthOptTCopyPMF M hk htk hm hmk =
      (initialTCopyPMF hk htk).bind fun xs =>
        (depthOptCircPermPMF M hk hm hmk).map fun cp i => cp.2 (xs i) := by
  rw [depthOptTCopyPMF, permTCopyPMF_eq, depthOptPermPMF]
  refine congrArg (PMF.bind (initialTCopyPMF hk htk)) (funext fun xs => ?_)
  rw [PMF.map_comp]; rfl

private theorem depthOptStage1PMF_support (n m M : ℕ) (hm : 0 < m) :
    ∀ (s : ℕ) (p : LayeredCircuit n × Equiv.Perm (Fin n → Bool)),
      p ∈ (depthOptStage1PMF n m M hm s).support →
        (∀ x, p.1.toCircuit.eval (Cslib.Quantum.ket x) = Cslib.Quantum.ket (p.2 x)) ∧
          p.1.depth ≤ (stage1Schedule n m hm s).length * M ∧
          p.1.ccxDepth ≤ (stage1Schedule n m hm s).length * M * max 1 (m - 1) := by
  intro s
  induction hrem : n - s using Nat.strong_induction_on generalizing s with
  | ind rem ih =>
    intro p hp
    by_cases hcond : s < n ∧ m ≤ s
    · rw [depthOptStage1PMF] at hp
      simp only [hcond, and_self, ↓reduceDIte] at hp
      rw [stage1Schedule]
      simp only [hcond, and_self, ↓reduceIte, List.length_cons]
      set d := min (s / m) (n - s)
      have hd_pos : 0 < d := lt_min (Nat.div_pos hcond.2 hm) (by omega)
      have hsub : n - (s + d) < rem := by omega
      have hrec := ih (n - (s + d)) hsub (s + d) rfl
      have hstep := composeCircPerm_support
        (d₁ := M) (d₂ := (stage1Schedule n m hm (s + d)).length * M)
        (c₁ := M * max 1 (m - 1))
        (c₂ := (stage1Schedule n m hm (s + d)).length * M * max 1 (m - 1))
        (fun q hq => by
          rcases prmcBlockCircPermPMF_support M _ _ _ _ _ hq with ⟨he, hdp, hcc⟩
          exact ⟨he, hdp.le, hcc⟩)
        hrec p hp
      rcases hstep with ⟨he, hdp, hcc⟩
      refine ⟨he, ?_, ?_⟩
      · calc p.1.depth ≤ M + (stage1Schedule n m hm (s + d)).length * M := hdp
          _ = ((stage1Schedule n m hm (s + d)).length + 1) * M := by ring
      · calc p.1.ccxDepth
            ≤ M * max 1 (m - 1) +
                (stage1Schedule n m hm (s + d)).length * M * max 1 (m - 1) := hcc
          _ = ((stage1Schedule n m hm (s + d)).length + 1) * M * max 1 (m - 1) := by ring
    · rw [depthOptStage1PMF] at hp
      simp only [hcond, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      refine ⟨fun x => by simp, by simp, by simp⟩

private theorem depthOptStage2PMF_support (n k m M : ℕ) (hk : k ≤ n) (hm : 0 < m)
    (hmk : m ≤ n - k) :
    ∀ (pos : ℕ) (p : LayeredCircuit n × Equiv.Perm (Fin n → Bool)),
      p ∈ (depthOptStage2PMF n k m M hk hm hmk pos).support →
        (∀ x, p.1.toCircuit.eval (Cslib.Quantum.ket x) = Cslib.Quantum.ket (p.2 x)) ∧
          p.1.depth ≤ (stage2Chunks k ((n - k) / m) (Nat.div_pos hmk hm) pos).length * M ∧
          p.1.ccxDepth ≤
            (stage2Chunks k ((n - k) / m) (Nat.div_pos hmk hm) pos).length * M * max 1 (m - 1) := by
  intro pos
  induction hrem : k - pos using Nat.strong_induction_on generalizing pos with
  | ind rem ih =>
    intro p hp
    by_cases hlt : pos < k
    · rw [depthOptStage2PMF] at hp
      simp only [hlt, ↓reduceDIte] at hp
      rw [stage2Chunks]
      simp only [hlt, ↓reduceIte, List.length_cons]
      set p₂ := (n - k) / m
      set d := min p₂ (k - pos)
      have hd_pos : 0 < d := lt_min (Nat.div_pos hmk hm) (by omega)
      have hsub : k - (pos + d) < rem := by omega
      have hrec := ih (k - (pos + d)) hsub (pos + d) rfl
      have hstep := composeCircPerm_support
        (d₁ := M) (d₂ := (stage2Chunks k p₂ (Nat.div_pos hmk hm) (pos + d)).length * M)
        (c₁ := M * max 1 (m - 1))
        (c₂ := (stage2Chunks k p₂ (Nat.div_pos hmk hm) (pos + d)).length * M * max 1 (m - 1))
        (fun q hq => by
          rcases prmcBlockCircPermPMF_support M _ _ _ _ _ hq with ⟨he, hdp, hcc⟩
          exact ⟨he, hdp.le, hcc⟩)
        hrec p hp
      rcases hstep with ⟨he, hdp, hcc⟩
      refine ⟨he, ?_, ?_⟩
      · calc p.1.depth ≤ M + (stage2Chunks k p₂ (Nat.div_pos hmk hm) (pos + d)).length * M := hdp
          _ = ((stage2Chunks k p₂ (Nat.div_pos hmk hm) (pos + d)).length + 1) * M := by ring
      · calc p.1.ccxDepth
            ≤ M * max 1 (m - 1) +
                (stage2Chunks k p₂ (Nat.div_pos hmk hm) (pos + d)).length * M * max 1 (m - 1) := hcc
          _ = ((stage2Chunks k p₂ (Nat.div_pos hmk hm) (pos + d)).length + 1) * M *
                max 1 (m - 1) := by ring
    · rw [depthOptStage2PMF] at hp
      simp only [hlt, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      refine ⟨fun x => by simp, by simp, by simp⟩

/-- Every circuit `(C, π)` in the support of **Algorithm 4** (`depthOptCircPermPMF`) acts
faithfully on `initialSubsetState n k`, has parallel depth at most
`(2 * m * Nat.clog 2 n + 2 * m) * M`, and CCX depth at most
`(2 * m * Nat.clog 2 n + 2 * m) * M * max 1 (m - 1)` whenever `2 * k ≤ n` and `m ≤ k`. -/
theorem depthOptCircPermPMF_support_props {n k m : ℕ} (M : ℕ) (hkhalf : 2 * k ≤ n) (hm : 0 < m)
    (hmk : m ≤ k) {C : LayeredCircuit n} {π : Equiv.Perm (Fin n → Bool)}
    (hp : (C, π) ∈ (depthOptCircPermPMF (n := n) (k := k) (m := m)
      M (by omega) hm (by omega)).support) :
    C.toCircuit.eval (initialSubsetState n k) =
        subsetPhaseState ((initialSubset n k).map π.toEmbedding) (fun _ => false) ∧
      C.depth ≤ (2 * m * Nat.clog 2 n + 2 * m) * M ∧
      C.ccxDepth ≤ (2 * m * Nat.clog 2 n + 2 * m) * M * max 1 (m - 1) := by
  have hk : k ≤ n := by omega
  have hm_rem : m ≤ n - k := by omega
  have hcomb := composeCircPerm_support
    (depthOptStage1PMF_support n m M hm k)
    (depthOptStage2PMF_support n k m M hk hm hm_rem 0)
    (C, π) hp
  rcases hcomb with ⟨heval, hdp, hcc⟩
  have hL1 : (stage1Schedule n m hm k).length ≤ 2 * m * Nat.clog 2 n :=
    stage1Schedule_length_le n m k hm hmk
  have hL2 : (stage2Chunks k ((n - k) / m) (Nat.div_pos hm_rem hm) 0).length ≤ 2 * m := by
    refine stage2Chunks_length_le k ((n - k) / m) (Nat.div_pos hm_rem hm) (2 * m) 0 ?_
    have hdiv := Nat.div_add_mod (n - k) m
    have hmod := Nat.mod_lt (n - k) hm
    have hq1 : 1 ≤ (n - k) / m := Nat.div_pos hm_rem hm
    have h1 : n - k ≤ 2 * m * ((n - k) / m) := by nlinarith
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [initialSubsetState_eq]
    exact circuit_eval_subsetPhaseState_of_perm _ π heval (initialSubset n k) (fun _ => false)
  · calc C.depth
        ≤ (stage1Schedule n m hm k).length * M +
            (stage2Chunks k ((n - k) / m) (Nat.div_pos hm_rem hm) 0).length * M := hdp
      _ ≤ (2 * m * Nat.clog 2 n) * M + (2 * m) * M :=
          Nat.add_le_add (Nat.mul_le_mul_right M hL1) (Nat.mul_le_mul_right M hL2)
      _ = (2 * m * Nat.clog 2 n + 2 * m) * M := by ring
  · calc C.ccxDepth
        ≤ (stage1Schedule n m hm k).length * M * max 1 (m - 1) +
            (stage2Chunks k ((n - k) / m) (Nat.div_pos hm_rem hm) 0).length * M *
              max 1 (m - 1) := hcc
      _ ≤ (2 * m * Nat.clog 2 n) * M * max 1 (m - 1) + (2 * m) * M * max 1 (m - 1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right M hL1))
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right M hL2))
      _ = (2 * m * Nat.clog 2 n + 2 * m) * M * max 1 (m - 1) := by ring

private theorem depthOptStage1_closeTo_partialUniform {n k m t : ℕ} (M : ℕ) {B : ℝ}
    (hk : k ≤ n) (htk : t ≤ 2 ^ k) (hm : 0 < m) (hmk : m ≤ k) (ht_inj : 2 * t ^ 2 ≤ 2 ^ k)
    (hB0 : 0 ≤ B)
    (hB : ∀ s (hs : k ≤ s), s ≤ n → rmcRankFailProbIID s m t M (hmk.trans hs) ≤ B) :
    ∀ s (hs : k ≤ s), s ≤ n →
      CloseTo
        ((partialUniformPMF (n := n) htk hs).bind fun xs =>
          (depthOptStage1PMF n m M hm s).map fun p i => p.2 (xs i))
        (partialUniformPMF (n := n) htk hk)
        (ENNReal.ofReal (2 * ((n - s : ℕ) : ℝ) * B)) := by
  intro s
  induction hrem : n - s using Nat.strong_induction_on generalizing s with
  | ind rem ih =>
    intro hs hsn
    by_cases hlt : s < n
    · have hcond : s < n ∧ m ≤ s := ⟨hlt, hmk.trans hs⟩
      let p := s / m
      let d := min p (n - s)
      have hpm : p * m ≤ s := Nat.div_mul_le_self s m
      have hd : d ≤ p := min_le_left _ _
      have hsd : s + d ≤ n := by omega
      have hdisj : ∀ (a : Fin s) (b : Fin d), prefixEmb hsn a ≠ intervalEmb s d hsd b :=
        fun a b heq => by have hv := congrArg Fin.val heq; simp at hv; omega
      have hstep_rw : depthOptStage1PMF n m M hm s =
          composeCircPerm
            (prmcBlockCircPermPMF M hpm hd (prefixEmb hsn) (intervalEmb s d hsd) hdisj)
            (depthOptStage1PMF n m M hm (s + d)) := by
        rw [depthOptStage1PMF]
        simp only [hcond, and_self, ↓reduceDIte]
        rfl
      rw [hstep_rw, bind_composeCircPerm_tCopy]
      have hblock_eq : ((partialUniformPMF (n := n) htk hs).bind fun xs =>
            (prmcBlockCircPermPMF M hpm hd (prefixEmb hsn) (intervalEmb s d hsd) hdisj).map
              fun q i => q.2 (xs i)) =
          (partialUniformPMF (n := n) htk hs).bind fun xs =>
            (prmcLayersPMF hpm M).bind fun Ls =>
              (PMF.uniformOfFintype (Fin M → Fin d → Bool)).map fun Ts i =>
                blockUpdatePerm (prefixEmb hsn) (intervalEmb s d hsd) hdisj
                  (fun j r => (Ls r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩) Ts (xs i) := by
        refine congrArg (PMF.bind _) (funext fun xs => ?_)
        simp only [prmcBlockCircPermPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
      have h1_raw := prmcBlock_closeTo_resampleRegion (M := M) hpm hd hcond.2 (prefixEmb hsn)
        (intervalEmb s d hsd) hdisj (partialUniformPMF (n := n) htk hs)
      rw [← hblock_eq, partialUniformPMF_bind_resampleRegion_interval htk hs hsd] at h1_raw
      have hfail_le : ((d : ℝ≥0∞) * ((partialUniformPMF (n := n) htk hs).bind fun xs =>
            (rmcControlsPMF hcond.2 M).map fun cs => (xs, cs)).toOuterMeasure
              { q | (activationMatrix (fun i => q.1 i ∘ prefixEmb hsn) q.2).rank ≠ t }) ≤
          ENNReal.ofReal (2 * (d : ℝ) * B) := by
        have hp_le := partialUniformPMF_rmc_fail_prob_le (M := M) htk hs hsn hcond.2 ht_inj
        calc
          (d : ℝ≥0∞) * _ ≤ (d : ℝ≥0∞) * ENNReal.ofReal (2 * rmcRankFailProbIID s m t M hcond.2) :=
            mul_le_mul_of_nonneg_left hp_le bot_le
          _ ≤ (d : ℝ≥0∞) * ENNReal.ofReal (2 * B) :=
            mul_le_mul_of_nonneg_left
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hB s hs hsn) (by norm_num)))
              bot_le
          _ = ENNReal.ofReal (2 * (d : ℝ) * B) := by
            rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
            congr 1; ring
      have h1 := h1_raw.mono hfail_le
      have hd_pos : 0 < d := lt_min (Nat.div_pos hcond.2 hm) (by omega)
      have h2 := ih (n - (s + d)) (by omega) (s + d) rfl (by omega) hsd
      have hcomb := (h1.bind_left _).trans h2
      have hadd_eq : ENNReal.ofReal (2 * (d : ℝ) * B) +
          ENNReal.ofReal (2 * ((n - (s + d) : ℕ) : ℝ) * B) =
          ENNReal.ofReal (2 * ((n - s : ℕ) : ℝ) * B) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have hnat : d + (n - (s + d)) = n - s := by omega
        have hreal : (d : ℝ) + ((n - (s + d) : ℕ) : ℝ) = ((n - s : ℕ) : ℝ) := by
          exact_mod_cast hnat
        nlinarith
      rwa [hadd_eq, hrem] at hcomb
    · have hseq : s = n := by omega
      subst s
      have hbase : depthOptStage1PMF n m M hm n = PMF.pure ([], Equiv.refl _) := by
        rw [depthOptStage1PMF]
        simp
      rw [hbase]
      have hid : ((partialUniformPMF (n := n) htk hs).bind fun xs =>
          (PMF.pure (([] : LayeredCircuit n), Equiv.refl _)).map fun p i => p.2 (xs i)) =
          partialUniformPMF (n := n) htk hs := by
        simp only [PMF.pure_map, Equiv.refl_apply]
        exact PMF.bind_pure _
      rw [hid, ← hrem, Nat.sub_self]
      simp only [Nat.cast_zero, mul_zero, zero_mul, ENNReal.ofReal_zero]
      exact CloseTo.refl (partialUniformPMF (n := n) htk hk)

private theorem depthOptStage2_closeTo_uniform {n k m t : ℕ} (M : ℕ)
    (hk : k ≤ n) (htk : t ≤ 2 ^ k) (hm : 0 < m) (hmk : m ≤ n - k) :
    ∀ pos (hpos : pos ≤ k),
      CloseTo
        ((stage2IdealPMF hk htk hpos).bind fun xs =>
          (depthOptStage2PMF n k m M hk hm hmk pos).map fun p i => p.2 (xs i))
        (PMF.uniformOfFintype (Fin t → Fin n → Bool))
        (ENNReal.ofReal (((k - pos : ℕ) : ℝ) * rmcRankFailProbIID (n - k) m t M hmk)) := by
  intro pos
  induction hrem : k - pos using Nat.strong_induction_on generalizing pos with
  | ind rem ih =>
    intro hpos
    by_cases hlt : pos < k
    · let p := (n - k) / m
      let d := min p (k - pos)
      have hpm : p * m ≤ n - k := Nat.div_mul_le_self (n - k) m
      have hd : d ≤ p := min_le_left _ _
      have hpd : pos + d ≤ n := by omega
      have hdisj : ∀ (a : Fin (n - k)) (b : Fin d),
          intervalEmb k (n - k) (by omega) a ≠ intervalEmb pos d hpd b := fun a b heq => by
        have hv := congrArg Fin.val heq; simp at hv; omega
      have hstep_rw : depthOptStage2PMF n k m M hk hm hmk pos =
          composeCircPerm
            (prmcBlockCircPermPMF M hpm hd (intervalEmb k (n - k) (by omega))
              (intervalEmb pos d hpd) hdisj)
            (depthOptStage2PMF n k m M hk hm hmk (pos + d)) := by
        rw [depthOptStage2PMF]
        simp only [hlt, ↓reduceDIte]
        rfl
      rw [hstep_rw, bind_composeCircPerm_tCopy]
      have hblock_eq : ((stage2IdealPMF hk htk hpos).bind fun xs =>
            (prmcBlockCircPermPMF M hpm hd (intervalEmb k (n - k) (by omega))
              (intervalEmb pos d hpd) hdisj).map fun q i => q.2 (xs i)) =
          (stage2IdealPMF hk htk hpos).bind fun xs =>
            (prmcLayersPMF hpm M).bind fun Ls =>
              (PMF.uniformOfFintype (Fin M → Fin d → Bool)).map fun Ts i =>
                blockUpdatePerm (intervalEmb k (n - k) (by omega)) (intervalEmb pos d hpd) hdisj
                  (fun j r => (Ls r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩) Ts (xs i) := by
        refine congrArg (PMF.bind _) (funext fun xs => ?_)
        simp only [prmcBlockCircPermPMF, PMF.map_bind, PMF.map_comp, Function.comp_def]
      have h1 := prmcBlock_closeTo_resampleRegion (M := M) hpm hd hmk
        (intervalEmb k (n - k) (by omega)) (intervalEmb pos d hpd) hdisj
        (stage2IdealPMF hk htk hpos)
      rw [← hblock_eq, stage2IdealPMF_suffix_rmc_fail_prob hk htk hpos hmk,
        stage2IdealPMF_bind_interval hk htk (by omega : pos + d ≤ k)] at h1
      have hmul_eq : (d : ℝ≥0∞) * ENNReal.ofReal (rmcRankFailProbIID (n - k) m t M hmk) =
          ENNReal.ofReal ((d : ℝ) * rmcRankFailProbIID (n - k) m t M hmk) := by
        rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
      rw [hmul_eq] at h1
      have hd_pos : 0 < d := lt_min (Nat.div_pos hmk hm) (by omega)
      have h2 := ih (k - (pos + d)) (by omega) (pos + d) rfl (by omega)
      have hcomb := (h1.bind_left _).trans h2
      have hnn : 0 ≤ rmcRankFailProbIID (n - k) m t M hmk := by
        rw [rmcRankFailProbIID_eq_sum]
        exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ => by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      have hadd_eq : ENNReal.ofReal ((d : ℝ) * rmcRankFailProbIID (n - k) m t M hmk) +
          ENNReal.ofReal (((k - (pos + d) : ℕ) : ℝ) * rmcRankFailProbIID (n - k) m t M hmk) =
          ENNReal.ofReal (((k - pos : ℕ) : ℝ) * rmcRankFailProbIID (n - k) m t M hmk) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        have hnat : d + (k - (pos + d)) = k - pos := by omega
        have hreal : (d : ℝ) + ((k - (pos + d) : ℕ) : ℝ) = ((k - pos : ℕ) : ℝ) := by
          exact_mod_cast hnat
        nlinarith
      rwa [hadd_eq, hrem] at hcomb
    · have hpeq : pos = k := by omega
      subst pos
      have hbase : depthOptStage2PMF n k m M hk hm hmk k = PMF.pure ([], Equiv.refl _) := by
        rw [depthOptStage2PMF]
        simp
      rw [hbase]
      have hid : ((stage2IdealPMF hk htk le_rfl).bind fun xs =>
          (PMF.pure (([] : LayeredCircuit n), Equiv.refl _)).map fun p i => p.2 (xs i)) =
          PMF.uniformOfFintype (Fin t → Fin n → Bool) := by
        simp only [PMF.pure_map, Equiv.refl_apply]
        rw [PMF.bind_pure, stage2IdealPMF_k hk htk]
      rw [hid, ← hrem, Nat.sub_self]
      simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero]
      exact CloseTo.refl (PMF.uniformOfFintype (Fin t → Fin n → Bool))

/-- **Master Finite-Sample Coupling for Algorithm 4** (to uniform distinct `t`-tuples). -/
theorem depthOptTCopyPMF_closeTo_distinct {n k m t : ℕ} (M : ℕ) {B₁ : ℝ}
    (hk : k ≤ n) (htk : t ≤ 2 ^ k) (hm : 0 < m) (hmk : m ≤ k) (hm_rem : m ≤ n - k)
    (ht_inj : 2 * t ^ 2 ≤ 2 ^ k) (hB₁0 : 0 ≤ B₁)
    (hB₁ : ∀ s (hs : k ≤ s), s ≤ n → rmcRankFailProbIID s m t M (hmk.trans hs) ≤ B₁) :
    CloseTo (depthOptTCopyPMF M hk htk hm hm_rem)
      (uniformDistinctTCopyPMF (htk.trans (Nat.pow_le_pow_right (by norm_num) hk)))
      (ENNReal.ofReal (2 * ((n - k : ℕ) : ℝ) * B₁ +
        (k : ℝ) * rmcRankFailProbIID (n - k) m t M hm_rem + (t : ℝ) ^ 2 / (2 : ℝ) ^ n)) := by
  have htn : t ≤ 2 ^ n := htk.trans (Nat.pow_le_pow_right (by norm_num) hk)
  have hrew : depthOptTCopyPMF M hk htk hm hm_rem =
      ((partialUniformPMF (n := n) htk le_rfl).bind fun xs =>
        (depthOptStage1PMF n m M hm k).map fun p i => p.2 (xs i)).bind fun ys =>
          (depthOptStage2PMF n k m M hk hm hm_rem 0).map fun q i => q.2 (ys i) := by
    rw [depthOptTCopyPMF, permTCopyPMF_eq, depthOptPermPMF, depthOptCircPermPMF,
      ← partialUniformPMF_k_eq_initial hk htk]
    trans ((partialUniformPMF (n := n) htk le_rfl).bind fun xs =>
      (composeCircPerm (depthOptStage1PMF n m M hm k)
        (depthOptStage2PMF n k m M hk hm hm_rem 0)).map fun p i => p.2 (xs i))
    · refine congrArg (PMF.bind _) (funext fun xs => ?_)
      rw [PMF.map_comp]; rfl
    · exact bind_composeCircPerm_tCopy _ _ _
  rw [hrew]
  have h1 := depthOptStage1_closeTo_partialUniform M hk htk hm hmk ht_inj hB₁0 hB₁ k le_rfl hk
  have h2 := depthOptStage2_closeTo_uniform M hk htk hm hm_rem 0 (Nat.zero_le k)
  rw [stage2IdealPMF_zero hk htk, Nat.sub_zero] at h2
  have h3 := closeTo_uniform_iid_distinct htn
  rw [← uniformDistinctTCopyPMF_eq htn] at h3
  have hnn2 : 0 ≤ rmcRankFailProbIID (n - k) m t M hm_rem := by
    rw [rmcRankFailProbIID_eq_sum]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
  have hcomb := ((h1.bind_left _).trans h2).trans h3
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hcomb
  exact hcomb

/-! ### Theorems 3 and 4 (`main.tex:321-343`) -/

/-- **Theorem 3 (`\label{thm:CCX-low-depth-randomization}`, `main.tex:321-328`)**:
For `k(n) = \omega(\log n)` with `2 k(n) \le n`, `t(n) \le k(n) / 2`,
`M(n) = \alpha t = \omega(\log n)` with `8 t(n) \le M(n)`, and `m = 2`:
1. Every circuit produced by Algorithm 4 has parallel depth and CCX depth at most
   `(4 \lceil \log_2 n \rceil + 4) \cdot M(n)` (`= O(\alpha t \log n)`) and acts faithfully as a
   unitary permutation on `initialSubsetState n (k n)`.
2. There exists a `Negligible` `\varepsilon(n)` such that eventually `depthOptTCopyPMF` is
   `\varepsilon(n)`-`CloseTo` `uniformDistinctTCopyPMF` and `stochasticSubsetPMF` is
   `\varepsilon(n)`-`CloseTo` uniform on `SubsetSet n (t n)`. -/
theorem thm_CCX_low_depth_randomization {k t M : ℕ → ℕ}
    (hk : SuperLog k) (hkhalf : ∀ᶠ n in atTop, 2 * k n ≤ n)
    (hM : SuperLog M) (hts : ∀ᶠ n in atTop, t n ≤ k n / 2)
    (hMt : ∀ᶠ n in atTop, 8 * t n ≤ M n) :
    (∀ᶠ n in atTop, ∃ (hkn : k n ≤ n) (hm_rem : 2 ≤ n - k n),
      ∀ p ∈ (depthOptCircPermPMF (n := n) (k := k n) (m := 2) (M n) hkn
          (by norm_num) hm_rem).support,
        p.1.toCircuit.eval (initialSubsetState n (k n)) =
          subsetPhaseState ((initialSubset n (k n)).map p.2.toEmbedding) (fun _ => false) ∧
        p.1.depth ≤ (4 * Nat.clog 2 n + 4) * M n ∧
        p.1.ccxDepth ≤ (4 * Nat.clog 2 n + 4) * M n) ∧
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ᶠ n in atTop, ∃ (hkn : k n ≤ n) (htk : t n ≤ 2 ^ k n) (hm_rem : 2 ≤ n - k n),
        CloseTo (depthOptTCopyPMF (m := 2) (M n) hkn htk (by norm_num) hm_rem)
          (uniformDistinctTCopyPMF (htk.trans (Nat.pow_le_pow_right (by norm_num) hkn))) (ε n) ∧
        CloseTo (stochasticSubsetPMF htk
            (depthOptSubsetPMF (m := 2) (M n) hkn (by norm_num) hm_rem))
          (@PMF.uniformOfFintype (SubsetSet n (t n)) _
            (nonempty_subsetSet (htk.trans (Nat.pow_le_pow_right (by norm_num) hkn)))) (ε n) := by
  constructor
  · filter_upwards [hk.tendsto_atTop.eventually_ge_atTop 2, hkhalf] with n hk2 hkh
    refine ⟨by omega, by omega, fun ⟨C, π⟩ hp => ?_⟩
    rcases depthOptCircPermPMF_support_props (M n) hkh (by norm_num : 0 < 2) hk2 hp with
      ⟨he, hdp, hcc⟩
    refine ⟨he, by simpa using hdp, by simpa using hcc⟩
  · have hsuper : SuperLogReal (fun n => ((min (k n / 2) (M n / 8) : ℕ) : ℝ) / 4) := by
      have h1 : SuperLogReal (fun n => ((k n / 2 : ℕ) : ℝ)) := by
        refine (hk.toSuperLogReal.const_mul (by norm_num : (0 : ℝ) < 1 / 4)).mono ?_
        filter_upwards [hk.tendsto_atTop.eventually_ge_atTop 4] with n hn
        have : (k n : ℝ) ≤ 4 * ((k n / 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k n ≤ 4 * (k n / 2))
        linarith
      have h2 : SuperLogReal (fun n => ((M n / 8 : ℕ) : ℝ)) := by
        refine (hM.toSuperLogReal.const_mul (by norm_num : (0 : ℝ) < 1 / 16)).mono ?_
        filter_upwards [hM.tendsto_atTop.eventually_ge_atTop 16] with n hn
        have : (M n : ℝ) ≤ 16 * ((M n / 8 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : M n ≤ 16 * (M n / 8))
        linarith
      refine ((h1.min h2).const_mul (by norm_num : (0 : ℝ) < 1 / 4)).mono
        (Eventually.of_forall fun n => by rw [Nat.cast_min]; ring_nf; rfl)
    have hpoly_2n : Cslib.PolynomiallyBounded (fun n => 2 * n) := by
      rw [Cslib.polynomiallyBounded_iff_le]
      exact ⟨2, 1, fun n => by simp only [pow_one]; omega⟩
    have ht_poly : Cslib.PolynomiallyBounded t := by
      have hbound : ∀ᶠ n in atTop, t n ≤ n := by
        filter_upwards [hkhalf, hts] with n h1 h2; omega
      rcases eventually_atTop.mp hbound with ⟨N, hN⟩
      let C := Finset.sup (Finset.range (N + 1)) t + 1
      rw [Cslib.polynomiallyBounded_iff_le]
      refine ⟨C, 1, fun n => ?_⟩
      by_cases hn : N ≤ n
      · have h1 := hN n hn
        have hC : 1 ≤ C := by omega
        have h2 : n ≤ C * (n + 1) ^ 1 := by
          simp only [pow_one]
          exact le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_left _ hC)
        exact h1.trans h2
      · have hsup : t n ≤ Finset.sup (Finset.range (N + 1)) t :=
          Finset.le_sup (Finset.mem_range.mpr (by omega))
        have h2 : C ≤ C * (n + 1) ^ 1 := by
          simp only [pow_one]
          exact Nat.le_mul_of_pos_right C (by omega)
        omega
    let ε₁ : ℕ → ℝ≥0 := fun n =>
      ((2 * n : ℕ) : ℝ≥0) * Real.toNNReal (Real.exp (-((min (k n / 2) (M n / 8) : ℕ) : ℝ) / 4))
    let ε₂ : ℕ → ℝ≥0 := fun n => Real.toNNReal ((t n : ℝ) ^ 2 / (2 : ℝ) ^ n)
    have hneg1 : Cslib.Crypto.Negligible ε₁ := by
      simpa [ε₁, Nat.cast_min, neg_div] using negligible_poly_mul_exp_neg hpoly_2n hsuper
    have hneg2 : Cslib.Crypto.Negligible ε₂ := negligible_sq_div_two_pow ht_poly
    refine ⟨fun n => ε₁ n + ε₂ n, hneg1.add hneg2, ?_⟩
    filter_upwards [hk.tendsto_atTop.eventually_ge_atTop 16, hkhalf,
      hM.tendsto_atTop.eventually_ge_atTop 8, hts, hMt] with n hk16 hkh hM8 htsn hMtn
    have hkn : k n ≤ n := by omega
    have hmk : 2 ≤ k n := by omega
    have hm_rem : 2 ≤ n - k n := by omega
    have htinj : 2 * (t n) ^ 2 ≤ 2 ^ k n := by
      have hsq : ∀ m, 16 ≤ m → 2 * (m / 2) ^ 2 ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ j ih =>
          by_cases hj : j = 15
          · subst hj; norm_num
          · have hih := ih (by omega)
            rw [pow_succ' 2 j]
            have hsq1 : ((j + 1) / 2) ^ 2 ≤ (j / 2 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have hj2 : 8 ≤ j / 2 := by omega
            have hsq2 : (j / 2 + 1) ^ 2 ≤ 2 * (j / 2) ^ 2 := by nlinarith
            nlinarith
      have h2 := hsq (k n) hk16
      have h3 : (t n) ^ 2 ≤ (k n / 2) ^ 2 := Nat.pow_le_pow_left htsn 2
      nlinarith
    have htk : t n ≤ 2 ^ k n := by nlinarith
    let B₁ : ℝ := Real.exp (-((min (k n / 2) (M n / 8) : ℕ) : ℝ) / 4)
    have hB₁ : ∀ s (hs : k n ≤ s), s ≤ n →
        rmcRankFailProbIID s 2 (t n) (M n) (hmk.trans hs) ≤ B₁ := by
      intro s hs _
      refine (rmc_ccx_fail_prob_iid_le_exp (hmk.trans hs) (by omega) hMtn hM8).trans
        (Real.exp_le_exp.mpr ?_)
      have hmin_r : ((min (k n / 2) (M n / 8) : ℕ) : ℝ) ≤
          ((min (s / 2) (M n / 8) : ℕ) : ℝ) := by
        exact_mod_cast min_le_min_right (M n / 8) (Nat.div_le_div_right hs)
      linarith
    have hB_rem : rmcRankFailProbIID (n - k n) 2 (t n) (M n) hm_rem ≤ B₁ := by
      refine (rmc_ccx_fail_prob_iid_le_exp hm_rem (by omega) hMtn hM8).trans
        (Real.exp_le_exp.mpr ?_)
      have hmin_r : ((min (k n / 2) (M n / 8) : ℕ) : ℝ) ≤
          ((min ((n - k n) / 2) (M n / 8) : ℕ) : ℝ) := by
        exact_mod_cast min_le_min_right (M n / 8) (by omega : k n / 2 ≤ (n - k n) / 2)
      linarith
    refine ⟨hkn, htk, hm_rem, ?_⟩
    have hclose := depthOptTCopyPMF_closeTo_distinct (M n) hkn htk (by norm_num) hmk hm_rem
      htinj (Real.exp_pos _).le hB₁
    have hle : ENNReal.ofReal (2 * ((n - k n : ℕ) : ℝ) * B₁ +
        (k n : ℝ) * rmcRankFailProbIID (n - k n) 2 (t n) (M n) hm_rem +
        (t n : ℝ) ^ 2 / (2 : ℝ) ^ n) ≤ ((ε₁ n + ε₂ n : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [ε₁, ε₂]
      rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ (Real.exp_pos _).le,
        Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (t n : ℝ) ^ 2 / (2 : ℝ) ^ n)]
      push_cast
      have hsub_r : ((n - k n : ℕ) : ℝ) + (k n : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hkn
      have hmul_k := mul_le_mul_of_nonneg_left hB_rem (Nat.cast_nonneg (k n))
      have hB1_pos : 0 ≤ B₁ := (Real.exp_pos _).le
      have hk_nn : 0 ≤ (k n : ℝ) := Nat.cast_nonneg _
      have hB1_eq : Real.exp (-min ((k n / 2 : ℕ) : ℝ) ((M n / 8 : ℕ) : ℝ) / 4) = B₁ := by
        dsimp only [B₁]; rw [Nat.cast_min]
      rw [hB1_eq]
      nlinarith
    have hdist := hclose.mono hle
    exact ⟨hdist, stochasticSubsetPMF_closeTo_uniform_of_tCopy hkn htk _ hdist⟩

/-- **Theorem 4 (`\label{thm:MCX-low-depth-randomization}`, `main.tex:330-343`)**:
For `k(n) = \omega(\log n)` with `2 k(n) \le n`, `2 \le t(n) = \mathrm{poly}(n)`,
`\alpha(n) = \omega(\log n)`, and `m(n) = \lceil \log_2 t(n) \rceil`, `M(n) = \alpha(n) t(n)`:
1. Every circuit produced by Algorithm 4 acts faithfully on `initialSubsetState n (k n)` and has
   CCX depth at most `(2 m(n) \lceil \log_2 n \rceil + 2 m(n)) \alpha(n) t(n) \max(1, m(n) - 1)`
   (`= O(\alpha t (\log n) (\log t)^2) = \omega(\log n) O(t [\log t]^2)`).
2. There exists a `Negligible` `\varepsilon(n)` such that eventually `depthOptTCopyPMF` is
   `\varepsilon(n)`-`CloseTo` `uniformDistinctTCopyPMF` and `stochasticSubsetPMF` is
   `\varepsilon(n)`-`CloseTo` uniform on `SubsetSet n (t n)`. -/
theorem thm_MCX_low_depth_randomization {k t α : ℕ → ℕ}
    (hk : SuperLog k) (hkhalf : ∀ᶠ n in atTop, 2 * k n ≤ n)
    (ht : Cslib.PolynomiallyBounded t) (ht2 : ∀ᶠ n in atTop, 2 ≤ t n)
    (hα : SuperLog α) :
    (∀ᶠ n in atTop, ∃ (hkn : k n ≤ n) (hm : 0 < Nat.clog 2 (t n))
      (hm_rem : Nat.clog 2 (t n) ≤ n - k n),
      ∀ p ∈ (depthOptCircPermPMF (n := n) (k := k n) (m := Nat.clog 2 (t n))
          (α n * t n) hkn hm hm_rem).support,
        p.1.toCircuit.eval (initialSubsetState n (k n)) =
          subsetPhaseState ((initialSubset n (k n)).map p.2.toEmbedding) (fun _ => false) ∧
        p.1.depth ≤ (2 * Nat.clog 2 (t n) * Nat.clog 2 n + 2 * Nat.clog 2 (t n)) * (α n * t n) ∧
        p.1.ccxDepth ≤ (2 * Nat.clog 2 (t n) * Nat.clog 2 n + 2 * Nat.clog 2 (t n)) *
          (α n * t n) * max 1 (Nat.clog 2 (t n) - 1)) ∧
    ∃ ε : ℕ → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ᶠ n in atTop, ∃ (hkn : k n ≤ n) (htk : t n ≤ 2 ^ k n) (hm : 0 < Nat.clog 2 (t n))
        (hm_rem : Nat.clog 2 (t n) ≤ n - k n),
        CloseTo (depthOptTCopyPMF (m := Nat.clog 2 (t n)) (α n * t n) hkn htk hm hm_rem)
          (uniformDistinctTCopyPMF (htk.trans (Nat.pow_le_pow_right (by norm_num) hkn))) (ε n) ∧
        CloseTo (stochasticSubsetPMF htk
            (depthOptSubsetPMF (m := Nat.clog 2 (t n)) (α n * t n) hkn hm hm_rem))
          (@PMF.uniformOfFintype (SubsetSet n (t n)) _
            (nonempty_subsetSet (htk.trans (Nat.pow_le_pow_right (by norm_num) hkn)))) (ε n) := by
  rcases eventually_clog_two_le_mul_log ht with ⟨C, hC, hclog⟩
  have hlog_ge1_ev : ∀ᶠ (n : ℕ) in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 4] with n hn4
    have h4 : Real.exp 1 ≤ (n : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h4
  constructor
  · filter_upwards [ht2, hkhalf, hk.eventually_mul_log_le (C + 1), hclog, hlog_ge1_ev] with
      n htn hkh hkl hcl hl1
    have hmk : Nat.clog 2 (t n) ≤ k n := by
      have : (Nat.clog 2 (t n) : ℝ) ≤ (k n : ℝ) := by nlinarith
      exact_mod_cast this
    have hm : 0 < Nat.clog 2 (t n) := Nat.clog_pos (by norm_num) (by omega)
    refine ⟨by omega, hm, by omega, fun ⟨C_circ, π⟩ hp =>
      depthOptCircPermPMF_support_props (α n * t n) hkh hm hmk hp⟩
  · have hsuper : SuperLogReal (fun n => min ((α n : ℝ) / 8000) ((k n : ℝ) / 40000)) :=
      ((hα.toSuperLogReal.const_mul (by norm_num : (0 : ℝ) < 1 / 8000)).min
        (hk.toSuperLogReal.const_mul (by norm_num : (0 : ℝ) < 1 / 40000))).mono
        (Eventually.of_forall fun n => by ring_nf; rfl)
    have hpoly : Cslib.PolynomiallyBounded (fun n => 2 * n * (mcxSmallTBound + 3 * t n)) := by
      rw [Cslib.polynomiallyBounded_iff_le] at ht ⊢
      rcases ht with ⟨c, d, hcd⟩
      refine ⟨2 * (mcxSmallTBound + 3 * c), d + 1, fun n => ?_⟩
      have h1 : 1 ≤ (n + 1) ^ d := one_le_pow₀ (by omega)
      have h2 := hcd n
      have h3 : mcxSmallTBound + 3 * t n ≤ (mcxSmallTBound + 3 * c) * (n + 1) ^ d := by
        have ha : mcxSmallTBound ≤ mcxSmallTBound * (n + 1) ^ d :=
          Nat.le_mul_of_pos_right _ (by omega)
        have hb : 3 * t n ≤ 3 * c * (n + 1) ^ d := by nlinarith
        nlinarith
      calc
        2 * n * (mcxSmallTBound + 3 * t n)
          ≤ 2 * (n + 1) * ((mcxSmallTBound + 3 * c) * (n + 1) ^ d) :=
            Nat.mul_le_mul (by omega) h3
        _ = 2 * (mcxSmallTBound + 3 * c) * (n + 1) ^ (d + 1) := by rw [pow_succ]; ring
    let ε₁ : ℕ → ℝ≥0 := fun n =>
      ((2 * n * (mcxSmallTBound + 3 * t n) : ℕ) : ℝ≥0) *
        Real.toNNReal (Real.exp (-min ((α n : ℝ) / 8000) ((k n : ℝ) / 40000)))
    let ε₂ : ℕ → ℝ≥0 := fun n => Real.toNNReal ((t n : ℝ) ^ 2 / (2 : ℝ) ^ n)
    have hneg1 : Cslib.Crypto.Negligible ε₁ := negligible_poly_mul_exp_neg hpoly hsuper
    have hneg2 : Cslib.Crypto.Negligible ε₂ := negligible_sq_div_two_pow ht
    refine ⟨fun n => ε₁ n + ε₂ n, hneg1.add hneg2, ?_⟩
    filter_upwards [ht2, hkhalf, eventually_two_mul_sq_le_two_pow hk ht,
      hk.eventually_mul_log_le (20000 * C + 1), hclog, hlog_ge1_ev,
      hα.tendsto_atTop.eventually_ge_atTop 8000,
      eventually_log_mul_le_mul_superLog ht hα (c := 6) (ε := 1 / 8) (by norm_num) (by norm_num)]
      with n htn hkh htinj hkn_log hcl hl1 hαn hlogn
    have hk_ge : 20000 * Nat.clog 2 (t n) ≤ k n := by
      have : 20000 * (Nat.clog 2 (t n) : ℝ) ≤ (k n : ℝ) := by nlinarith
      exact_mod_cast this
    have hkn : k n ≤ n := by omega
    have hm : 0 < Nat.clog 2 (t n) := Nat.clog_pos (by norm_num) (by omega)
    have hmk : Nat.clog 2 (t n) ≤ k n := by omega
    have hm_rem : Nat.clog 2 (t n) ≤ n - k n := by omega
    have htk : t n ≤ 2 ^ k n := by nlinarith
    let B₁ : ℝ := ((mcxSmallTBound : ℝ) + 3 * (t n : ℝ)) *
      Real.exp (-min ((α n : ℝ) / 8000) ((k n : ℝ) / 40000))
    have hB₁ : ∀ s (hs : k n ≤ s), s ≤ n →
        rmcRankFailProbIID s (Nat.clog 2 (t n)) (t n) (α n * t n) (hmk.trans hs) ≤ B₁ := by
      intro s hs _
      refine (rmc_mcx_fail_prob_iid_le_exp htn (by omega) hαn hlogn).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity))
      exact min_le_min_left _ (by
        have : (k n : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        linarith)
    have hB_rem : rmcRankFailProbIID (n - k n) (Nat.clog 2 (t n)) (t n) (α n * t n) hm_rem ≤
        B₁ := by
      refine (rmc_mcx_fail_prob_iid_le_exp htn (by omega) hαn hlogn).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity))
      exact min_le_min_left _ (by
        have : (k n : ℝ) ≤ ((n - k n : ℕ) : ℝ) := by exact_mod_cast (by omega : k n ≤ n - k n)
        linarith)
    refine ⟨hkn, htk, hm, hm_rem, ?_⟩
    have hclose := depthOptTCopyPMF_closeTo_distinct (α n * t n) hkn htk hm hmk hm_rem
      htinj (by positivity) hB₁
    have hle : ENNReal.ofReal (2 * ((n - k n : ℕ) : ℝ) * B₁ +
        (k n : ℝ) * rmcRankFailProbIID (n - k n) (Nat.clog 2 (t n)) (t n) (α n * t n) hm_rem +
        (t n : ℝ) ^ 2 / (2 : ℝ) ^ n) ≤ ((ε₁ n + ε₂ n : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [ε₁, ε₂]
      rw [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ (Real.exp_pos _).le,
        Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (t n : ℝ) ^ 2 / (2 : ℝ) ^ n)]
      push_cast
      have hsub_r : ((n - k n : ℕ) : ℝ) + (k n : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hkn
      have hmul_k := mul_le_mul_of_nonneg_left hB_rem (Nat.cast_nonneg (k n))
      have hB1_nn : 0 ≤ B₁ := by positivity
      have hk_nn : 0 ≤ (k n : ℝ) := Nat.cast_nonneg _
      have h2nB : 2 * (n : ℝ) * B₁ =
          2 * (n : ℝ) * ((mcxSmallTBound : ℝ) + 3 * (t n : ℝ)) *
            Real.exp (-min ((α n : ℝ) / 8000) ((k n : ℝ) / 40000)) := by
        dsimp only [B₁]; ring
      nlinarith
    have hdist := hclose.mono hle
    exact ⟨hdist, stochasticSubsetPMF_closeTo_uniform_of_tCopy hkn htk _ hdist⟩

end Papers.arxiv_2411_03974

end
