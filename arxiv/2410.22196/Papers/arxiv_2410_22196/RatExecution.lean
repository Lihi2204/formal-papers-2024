module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alex Kalbach, Ted Chinburg,
"LLL Algorithm for Lattice Basis Reduction", arXiv:2410.22196 (v2),
https://arxiv.org/abs/2410.22196v2. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_22196.LLLAlgorithm

/-!
# Computable Exact-Rational LLL Execution Mirror and Worked 3D Trace

Computable exact-rational Gram–Schmidt orthogonalization and LLL state-machine mirror on
`Fin n → Fin k → ℚ`, exact step-by-step cast equivalence with `Papers.arxiv_2410_22196.lllTrace`,
and kernel-verified certification of the 6-step worked execution trace on `exampleBasis3D` from
Section 3 of Alex Kalbach and Ted Chinburg, *LLL Algorithm for Lattice Basis Reduction*
(`arXiv:2410.22196v2`).

## Main declarations

- **Computable exact-rational LLL mirror**: `Papers.arxiv_2410_22196.ratBasisToReal`,
  `Papers.arxiv_2410_22196.isRatBasis_ratBasisToReal`,
  `Papers.arxiv_2410_22196.exists_ratMatrix_of_isRatBasis`, `Papers.arxiv_2410_22196.ratDot`,
  `Papers.arxiv_2410_22196.lllRatGsoPrefix`, `Papers.arxiv_2410_22196.lllRatGso`,
  `Papers.arxiv_2410_22196.lllRatMu`, `Papers.arxiv_2410_22196.lllRatReducePair`,
  `Papers.arxiv_2410_22196.lllRatReduceFrom`, `Papers.arxiv_2410_22196.lllRatReduceStep`,
  `Papers.arxiv_2410_22196.lllRatOrderingBool`, `Papers.arxiv_2410_22196.lllRatStep`,
  `Papers.arxiv_2410_22196.lllRatTrace`.
- **Exact cast correspondence and worked 3D trace**:
  `Papers.arxiv_2410_22196.ratBasisToReal_lllRatGso`,
  `Papers.arxiv_2410_22196.lllRatMu_cast`,
  `Papers.arxiv_2410_22196.ratBasisToReal_lllRatReducePair`,
  `Papers.arxiv_2410_22196.ratBasisToReal_lllRatReduceFrom`,
  `Papers.arxiv_2410_22196.ratBasisToReal_lllRatReduceStep`,
  `Papers.arxiv_2410_22196.lllTrace_ratBasisToReal`,
  `Papers.arxiv_2410_22196.lllTerminates_ratBasisToReal_of_le`,
  `Papers.arxiv_2410_22196.lllStopTime_ratBasisToReal_eq`,
  `Papers.arxiv_2410_22196.lllOutput_ratBasisToReal_eq`,
  `Papers.arxiv_2410_22196.lllTerminates_exampleBasis3D`,
  `Papers.arxiv_2410_22196.lllStopTime_exampleBasis3D`,
  `Papers.arxiv_2410_22196.lllOutput_exampleBasis3D`.

## Source correspondence

Corresponds to Section 3 (`main.tex:284-332`) and Section 4 (`main.tex:608-636`) of
`main.tex` (`arXiv:2410.22196v2`):
`Papers.arxiv_2410_22196.ratBasisToReal_lllRatGso`,
`Papers.arxiv_2410_22196.lllTrace_ratBasisToReal`,
`Papers.arxiv_2410_22196.lllTerminates_exampleBasis3D`,
`Papers.arxiv_2410_22196.lllStopTime_exampleBasis3D`,
`Papers.arxiv_2410_22196.lllOutput_exampleBasis3D`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_22196

open ZLattice

section RationalMirror
variable {n k : ℕ}

/-- Embeds `Q : Fin n → Fin k → ℚ` into `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def ratBasisToReal (Q : Fin n → Fin k → ℚ) : Fin n → EuclideanSpace ℝ (Fin k) :=
  fun j ↦ WithLp.toLp 2 fun r ↦ (Q j r : ℝ)

theorem ratBasisToReal_def (Q : Fin n → Fin k → ℚ) :
    ratBasisToReal Q = fun j ↦ WithLp.toLp 2 fun r ↦ (Q j r : ℝ) := rfl

@[simp, grind =] theorem ratBasisToReal_apply (Q : Fin n → Fin k → ℚ) (j : Fin n) (r : Fin k) :
    ratBasisToReal Q j r = (Q j r : ℝ) := rfl

/-- Every family embedded via `ratBasisToReal` satisfies `IsRatBasis`. -/
theorem isRatBasis_ratBasisToReal (Q : Fin n → Fin k → ℚ) : IsRatBasis (ratBasisToReal Q) :=
  fun j r ↦ ⟨Q j r, rfl⟩

/-- Every rational-coordinate family `B` in `ℝ^k` arises as `ratBasisToReal Q`. -/
theorem exists_ratMatrix_of_isRatBasis {B : Fin n → EuclideanSpace ℝ (Fin k)} (h : IsRatBasis B) :
    ∃ Q : Fin n → Fin k → ℚ, ratBasisToReal Q = B := by
  rw [isRatBasis_iff] at h; choose Q hQ using h
  exact ⟨Q, by ext j r; rw [ratBasisToReal_apply, hQ j r]⟩

/-- Computable rational dot product on `Fin k → ℚ`. -/
def ratDot (u v : Fin k → ℚ) : ℚ := Fin.foldl k (fun acc r ↦ acc + u r * v r) 0

theorem ratDot_def (u v : Fin k → ℚ) : ratDot u v = Fin.foldl k (fun acc r ↦ acc + u r * v r) 0 :=
  rfl

private lemma fin_foldl_add_eq_sum {α : Type*} [AddCommMonoid α] :
    ∀ (d : ℕ) (f : Fin d → α), Fin.foldl d (fun acc r ↦ acc + f r) 0 = ∑ r : Fin d, f r
  | 0, _ => by simp
  | d + 1, f => by
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, fin_foldl_add_eq_sum d (fun r ↦ f r.castSucc)]

private lemma ratDot_cast_eq_inner (u v : Fin k → ℚ) :
    (ratDot u v : ℝ) =
      inner ℝ (WithLp.toLp 2 fun r ↦ (u r : ℝ)) (WithLp.toLp 2 fun r ↦ (v r : ℝ)) := by
  rw [ratDot_def, fin_foldl_add_eq_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  push_cast; simp [mul_comm]

/-- Computable prefix accumulator for exact-rational Gram–Schmidt orthogonalization. -/
def lllRatGsoPrefix (Q : Fin n → Fin k → ℚ) : (m : ℕ) → m ≤ n → Fin n → Fin k → ℚ
  | 0, _ => Q
  | m + 1, hm =>
    let G := lllRatGsoPrefix Q m (Nat.le_of_succ_le hm); let i : Fin n := ⟨m, hm⟩
    Function.update G i fun r ↦ Q i r - Fin.foldl m (fun acc s ↦
      let j : Fin n := ⟨s.1, s.2.trans hm⟩
      acc + (ratDot (Q i) (G j) / ratDot (G j) (G j)) * G j r) 0

/-- Computable exact-rational Gram–Schmidt orthogonalization of `Q : Fin n → Fin k → ℚ`. -/
def lllRatGso (Q : Fin n → Fin k → ℚ) : Fin n → Fin k → ℚ := lllRatGsoPrefix Q n le_rfl

/-- Computable exact-rational Gram–Schmidt coefficient `μ_{i, j}` of `Q : Fin n → Fin k → ℚ`. -/
def lllRatMu (Q : Fin n → Fin k → ℚ) (i j : Fin n) : ℚ :=
  let gj := lllRatGso Q j; ratDot (Q i) gj / ratDot gj gj

theorem lllRatMu_def (Q : Fin n → Fin k → ℚ) (i j : Fin n) :
    lllRatMu Q i j = ratDot (Q i) (lllRatGso Q j) / ratDot (lllRatGso Q j) (lllRatGso Q j) := rfl

/-- Computable pairwise size-reduction update on `Fin n → Fin k → ℚ` using `nearestIntRat`. -/
def lllRatReducePair (Q : Fin n → Fin k → ℚ) (i j : Fin n) : Fin n → Fin k → ℚ :=
  let c : ℚ := nearestIntRat (lllRatMu Q i j); Function.update Q i (fun r ↦ Q i r - c * Q j r)

/-- Computable descending inner size-reduction loop on `Fin n → Fin k → ℚ`. -/
def lllRatReduceFrom (Q : Fin n → Fin k → ℚ) (i : Fin n) : (m : ℕ) → m ≤ i.1 → Fin n → Fin k → ℚ
  | 0, _ => Q
  | m + 1, hm => lllRatReduceFrom
      (lllRatReducePair Q i ⟨m, (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm).trans i.2⟩)
      i m (Nat.le_of_succ_le hm)

/-- Computable full inner size-reduction step at index `i` on `Fin n → Fin k → ℚ`. -/
def lllRatReduceStep (Q : Fin n → Fin k → ℚ) (i : Fin n) : Fin n → Fin k → ℚ :=
  lllRatReduceFrom Q i i.1 le_rfl

/-- Computable Boolean check for the adjacent Lovász ordering condition at `i` (`1 ≤ i.1`). -/
def lllRatOrderingBool (δ : ℚ) (Q : Fin n → Fin k → ℚ) (i : Fin n) (hi : 1 ≤ i.1) : Bool :=
  let iprev : Fin n :=
    ⟨i.1 - 1, (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hi) Nat.zero_lt_one).trans i.2⟩
  let G := lllRatGso Q; decide ((δ - (ratDot (Q i) (G iprev) / ratDot (G iprev) (G iprev)) ^ 2) *
    ratDot (G iprev) (G iprev) ≤ ratDot (G i) (G i))

/-- Computable single LLL iteration on `LLLState n (Fin k → ℚ)` with rational parameter `δ`. -/
def lllRatStep (δ : ℚ) (s : LLLState n (Fin k → ℚ)) : LLLState n (Fin k → ℚ) :=
  if h : 1 ≤ s.idx ∧ s.idx < n then
    let i : Fin n := ⟨s.idx, h.2⟩
    let iprev : Fin n := ⟨s.idx - 1, Nat.lt_of_le_of_lt (Nat.sub_le s.idx 1) h.2⟩
    let Q' := lllRatReduceStep s.basis i
    if lllRatOrderingBool δ Q' i h.1 then ⟨Q', s.idx + 1⟩
    else ⟨Q' ∘ Equiv.swap iprev i, max 1 (s.idx - 1)⟩
  else s

/-- Computable exact-rational execution trace of the LLL algorithm starting from `lllInitState Q`.
-/
def lllRatTrace (δ : ℚ) (Q : Fin n → Fin k → ℚ) : ℕ → LLLState n (Fin k → ℚ)
  | 0 => lllInitState Q
  | t + 1 => lllRatStep δ (lllRatTrace δ Q t)

@[simp, grind =] theorem lllRatTrace_zero (δ : ℚ) (Q : Fin n → Fin k → ℚ) :
    lllRatTrace δ Q 0 = lllInitState Q := rfl

@[simp, grind =] theorem lllRatTrace_succ (δ : ℚ) (Q : Fin n → Fin k → ℚ) (t : ℕ) :
    lllRatTrace δ Q (t + 1) = lllRatStep δ (lllRatTrace δ Q t) := rfl

private lemma euclidean_sum_smul_apply {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → EuclideanSpace ℝ (Fin k)) (r : Fin k) :
    (∑ j ∈ s, c j • v j) r = ∑ j ∈ s, c j * v j r := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).toAddMonoidHom
  change e (∑ j ∈ s, c j • v j) r = _; rw [map_sum, Finset.sum_apply]; rfl

private lemma ratBasisToReal_lllRatGsoPrefix (Q : Fin n → Fin k → ℚ) :
    ∀ (m : ℕ) (hm : m ≤ n) (i : Fin n), i.1 < m →
      ratBasisToReal (lllRatGsoPrefix Q m hm) i = gsoVec (ratBasisToReal Q) i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, i, hi => by
    let G := lllRatGsoPrefix Q m (Nat.le_of_succ_le hm); let im : Fin n := ⟨m, hm⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hne : i ≠ im := Fin.ne_of_val_ne (by dsimp [im]; omega)
      have hupd : ratBasisToReal (lllRatGsoPrefix Q (m + 1) hm) i = ratBasisToReal G i := by
        ext r; change (Function.update G im _ i r : ℝ) = (G i r : ℝ); rw [Function.update_of_ne hne]
      rw [hupd]; exact ratBasisToReal_lllRatGsoPrefix Q m (Nat.le_of_succ_le hm) i hlt
    · have him : i = im := Fin.ext heq; subst him; ext r
      change ((Function.update G im _ im r : ℚ) : ℝ) = gsoVec (ratBasisToReal Q) im r
      rw [Function.update_self, Rat.cast_sub, fin_foldl_add_eq_sum, Rat.cast_sum,
        gsoVec_eq_sub_sum (ratBasisToReal Q) im, PiLp.sub_apply, ratBasisToReal_apply,
        euclidean_sum_smul_apply]; congr 1
      refine Finset.sum_bij (fun (s : Fin m) _ ↦ (⟨s.1, s.2.trans hm⟩ : Fin n))
        (fun s _ ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr s.2))
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := n)) h))
        (fun j hj ↦ ⟨⟨j.1, Fin.lt_def.mp (Finset.mem_Iio.mp hj)⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun s _ ↦ ?_
      let j : Fin n := ⟨s.1, s.2.trans hm⟩
      have hjG := ratBasisToReal_lllRatGsoPrefix Q m (Nat.le_of_succ_le hm) j s.2
      rw [Rat.cast_mul, Rat.cast_div, ratDot_cast_eq_inner, ratDot_cast_eq_inner,
        show (G j r : ℝ) = gsoVec (ratBasisToReal Q) j r by rw [← hjG, ratBasisToReal_apply]]
      congr 1; change inner ℝ (ratBasisToReal Q im) (ratBasisToReal G j) /
        inner ℝ (ratBasisToReal G j) (ratBasisToReal G j) = gsoMu (ratBasisToReal Q) im j
      rw [hjG, real_inner_self_eq_norm_sq, gsoMu_def]

/-- Exact cast correspondence between computable `lllRatGso Q` and `gsoVec (ratBasisToReal Q)`. -/
theorem ratBasisToReal_lllRatGso (Q : Fin n → Fin k → ℚ) :
    ratBasisToReal (lllRatGso Q) = gsoVec (ratBasisToReal Q) :=
  funext fun i ↦ ratBasisToReal_lllRatGsoPrefix Q n le_rfl i i.2

/-- Exact cast correspondence between computable `lllRatMu` and `gsoMu (ratBasisToReal Q)`. -/
theorem lllRatMu_cast (Q : Fin n → Fin k → ℚ) (i j : Fin n) :
    (lllRatMu Q i j : ℝ) = gsoMu (ratBasisToReal Q) i j := by
  rw [lllRatMu_def, Rat.cast_div, ratDot_cast_eq_inner, ratDot_cast_eq_inner]
  change inner ℝ (ratBasisToReal Q i) (ratBasisToReal (lllRatGso Q) j) /
    inner ℝ (ratBasisToReal (lllRatGso Q) j) (ratBasisToReal (lllRatGso Q) j) = _
  rw [ratBasisToReal_lllRatGso, real_inner_self_eq_norm_sq, gsoMu_def]

/-- Exact cast correspondence between `lllRatReducePair Q i j` and `lllReducePair`. -/
theorem ratBasisToReal_lllRatReducePair (Q : Fin n → Fin k → ℚ) (i j : Fin n) :
    ratBasisToReal (lllRatReducePair Q i j) = lllReducePair (ratBasisToReal Q) i j := by
  ext s r; by_cases hsi : s = i
  · subst hsi
    rw [ratBasisToReal_apply, lllReducePair_apply_same, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, ← lllRatMu_cast, nearestInt_ratCast, ratBasisToReal_apply, ratBasisToReal_apply]
    change ((Function.update Q s _ s r : ℚ) : ℝ) = _; rw [Function.update_self]; push_cast; rfl
  · rw [ratBasisToReal_apply, lllReducePair_apply_ne _ i j hsi, ratBasisToReal_apply]
    change ((Function.update Q i _ s r : ℚ) : ℝ) = _; rw [Function.update_of_ne hsi]

/-- Exact cast correspondence between `lllRatReduceFrom Q i m hm` and `lllReduceFrom`. -/
theorem ratBasisToReal_lllRatReduceFrom (Q : Fin n → Fin k → ℚ) (i : Fin n) (m : ℕ)
    (hm : m ≤ i.1) :
    ratBasisToReal (lllRatReduceFrom Q i m hm) = lllReduceFrom (ratBasisToReal Q) i m hm := by
  induction m generalizing Q with
  | zero => rfl
  | succ _ ih =>
    change ratBasisToReal (lllRatReduceFrom (lllRatReducePair Q i _) i _ _) =
      lllReduceFrom (lllReducePair (ratBasisToReal Q) i _) i _ _
    rw [ih, ratBasisToReal_lllRatReducePair]

/-- Exact cast correspondence between `lllRatReduceStep Q i` and `lllReduceStep`. -/
theorem ratBasisToReal_lllRatReduceStep (Q : Fin n → Fin k → ℚ) (i : Fin n) :
    ratBasisToReal (lllRatReduceStep Q i) = lllReduceStep (ratBasisToReal Q) i :=
  ratBasisToReal_lllRatReduceFrom Q i i.1 le_rfl

private lemma lllRatOrderingBool_eq_true_iff (δ : ℚ) (Q : Fin n → Fin k → ℚ) (i : Fin n)
    (hi : 1 ≤ i.1) :
    lllRatOrderingBool δ Q i hi = true ↔ lllOrderingCond (δ : ℝ) (ratBasisToReal Q) i hi := by
  let iprev : Fin n := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩; let G := lllRatGso Q
  change decide ((δ - (ratDot (Q i) (G iprev) / ratDot (G iprev) (G iprev)) ^ 2) *
      ratDot (G iprev) (G iprev) ≤ ratDot (G i) (G i)) = true ↔ _
  rw [decide_eq_true_iff, lllOrderingCond_iff, ← Rat.cast_le (K := ℝ)]; push_cast
  have hmu : (ratDot (Q i) (G iprev) : ℝ) / (ratDot (G iprev) (G iprev) : ℝ) =
      gsoMu (ratBasisToReal Q) i iprev := by rw [← Rat.cast_div, ← lllRatMu_def, lllRatMu_cast]
  have hnorm : ∀ r : Fin n, (ratDot (G r) (G r) : ℝ) = ‖gsoVec (ratBasisToReal Q) r‖ ^ 2 :=
    fun r ↦ by
      rw [ratDot_cast_eq_inner]
      change inner ℝ (ratBasisToReal (lllRatGso Q) r) (ratBasisToReal (lllRatGso Q) r) = _
      rw [ratBasisToReal_lllRatGso, real_inner_self_eq_norm_sq]
  rw [hmu, hnorm iprev, hnorm i]

private lemma lllStep_ratBasisToReal (δ : ℚ) (s : LLLState n (Fin k → ℚ)) :
    lllStep (δ : ℝ) ⟨ratBasisToReal s.basis, s.idx⟩ =
      ⟨ratBasisToReal (lllRatStep δ s).basis, (lllRatStep δ s).idx⟩ := by
  by_cases h : 1 ≤ s.idx ∧ s.idx < n
  · obtain ⟨h1, hn⟩ := h
    by_cases hb : lllRatOrderingBool δ (lllRatReduceStep s.basis ⟨s.idx, hn⟩) ⟨s.idx, hn⟩ h1 = true
    · have hord : lllOrderingCond (δ : ℝ)
          (lllReduceStep (ratBasisToReal s.basis) ⟨s.idx, hn⟩) ⟨s.idx, hn⟩ h1 := by
        rw [← ratBasisToReal_lllRatReduceStep]
        exact (lllRatOrderingBool_eq_true_iff δ _ _ h1).mp hb
      have hr : lllRatStep δ s = ⟨lllRatReduceStep s.basis ⟨s.idx, hn⟩, s.idx + 1⟩ := by
        unfold lllRatStep; simp only [h1, hn, and_self, ↓reduceDIte, hb, ↓reduceIte]
      rw [lllStep_of_ordering (s := ⟨ratBasisToReal s.basis, s.idx⟩) h1 hn hord, hr,
        ratBasisToReal_lllRatReduceStep]
    · have hnot : ¬ lllOrderingCond (δ : ℝ)
          (lllReduceStep (ratBasisToReal s.basis) ⟨s.idx, hn⟩) ⟨s.idx, hn⟩ h1 := by
        rw [← ratBasisToReal_lllRatReduceStep]
        exact fun hord ↦ hb ((lllRatOrderingBool_eq_true_iff δ _ _ h1).mpr hord)
      have hr : lllRatStep δ s = ⟨lllRatReduceStep s.basis ⟨s.idx, hn⟩ ∘
          Equiv.swap ⟨s.idx - 1, Nat.lt_of_le_of_lt (Nat.sub_le s.idx 1) hn⟩ ⟨s.idx, hn⟩,
          max 1 (s.idx - 1)⟩ := by
        unfold lllRatStep
        simp only [h1, hn, and_self, ↓reduceDIte, hb, Bool.false_eq_true, ↓reduceIte]
      rw [lllStep_of_didSwap (s := ⟨ratBasisToReal s.basis, s.idx⟩) ⟨h1, hn, hnot⟩, hr]
      congr 1; rw [← ratBasisToReal_lllRatReduceStep]; rfl
  · have hr : lllRatStep δ s = s := by unfold lllRatStep; simp only [h, ↓reduceDIte]
    have hs : lllStep (δ : ℝ) ⟨ratBasisToReal s.basis, s.idx⟩ = ⟨ratBasisToReal s.basis, s.idx⟩ :=
      lllStep_of_not_cond h
    rw [hs, hr]

/-- Exact step-by-step correspondence between `lllTrace` and computable `lllRatTrace`. -/
theorem lllTrace_ratBasisToReal (δ : ℚ) (Q : Fin n → Fin k → ℚ) (t : ℕ) :
    lllTrace (δ : ℝ) (ratBasisToReal Q) t =
      ⟨ratBasisToReal (lllRatTrace δ Q t).basis, (lllRatTrace δ Q t).idx⟩ := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [lllTrace_succ, lllRatTrace_succ, ih, lllStep_ratBasisToReal]

/-- Termination certification for `ratBasisToReal Q` from computable `lllRatTrace δ Q`. -/
theorem lllTerminates_ratBasisToReal_of_le {δ : ℚ} {Q : Fin n → Fin k → ℚ} {T : ℕ}
    (hT : n ≤ (lllRatTrace δ Q T).idx) : LLLTerminates (δ : ℝ) (ratBasisToReal Q) :=
  ⟨T, by rw [lllTrace_ratBasisToReal]; exact hT⟩

/-- Exact stopping-time certification for `ratBasisToReal Q` from computable `lllRatTrace δ Q`. -/
theorem lllStopTime_ratBasisToReal_eq {δ : ℚ} {Q : Fin n → Fin k → ℚ}
    (h : LLLTerminates (δ : ℝ) (ratBasisToReal Q)) {T : ℕ} (hge : n ≤ (lllRatTrace δ Q T).idx)
    (hlt : ∀ t : Fin T, (lllRatTrace δ Q t.1).idx < n) :
    lllStopTime (δ : ℝ) (ratBasisToReal Q) h = T := by
  rw [lllStopTime_eq_iff]; refine ⟨by rw [lllTrace_ratBasisToReal]; exact hge, fun t ↦ ?_⟩
  rw [lllTrace_ratBasisToReal]; exact hlt t

/-- Exact output-basis certification for `ratBasisToReal Q` from computable `lllRatTrace δ Q`. -/
theorem lllOutput_ratBasisToReal_eq {δ : ℚ} {Q : Fin n → Fin k → ℚ}
    (h : LLLTerminates (δ : ℝ) (ratBasisToReal Q)) {T : ℕ} (hge : n ≤ (lllRatTrace δ Q T).idx) :
    lllOutput (δ : ℝ) (ratBasisToReal Q) h = ratBasisToReal (lllRatTrace δ Q T).basis := by
  rw [lllOutput_eq_trace_of_idx_ge h (by rw [lllTrace_ratBasisToReal]; exact hge),
    lllTrace_ratBasisToReal]

private def exampleBasis3DRat (j : Fin 3) : Fin 3 → ℚ :=
  if j = 0 then ![2, 3, 1] else if j = 1 then ![1, 2, -1] else ![-2, -2, 2]

private def reducedExampleBasis3DRat (j : Fin 3) : Fin 3 → ℚ :=
  if j = 0 then ![-1, 0, 1] else if j = 1 then ![0, 2, 0] else ![1, 1, 2]

private lemma exampleBasis3D_eq_ratBasisToReal :
    exampleBasis3D = ratBasisToReal exampleBasis3DRat := by
  ext j r; fin_cases j <;> fin_cases r <;> simp [exampleBasis3DRat, exampleBasis3D_apply]

private lemma three_fourths_cast : ((3 / 4 : ℚ) : ℝ) = (3 / 4 : ℝ) := by norm_num

private lemma lllRatTrace_exampleBasis3D_six_idx :
    3 ≤ (lllRatTrace (3 / 4) exampleBasis3DRat 6).idx := by decide +kernel

/-- The LLL algorithm with parameter `δ = 3 / 4` terminates on `exampleBasis3D`. -/
theorem lllTerminates_exampleBasis3D : LLLTerminates (3 / 4) exampleBasis3D := by
  rw [exampleBasis3D_eq_ratBasisToReal, ← three_fourths_cast]
  exact lllTerminates_ratBasisToReal_of_le lllRatTrace_exampleBasis3D_six_idx

/-- The LLL algorithm with parameter `δ = 3 / 4` terminates on `exampleBasis3D` in `6` steps. -/
theorem lllStopTime_exampleBasis3D :
    lllStopTime (3 / 4) exampleBasis3D lllTerminates_exampleBasis3D = 6 := by
  have hlt : ∀ t : Fin 6, (lllRatTrace (3 / 4) exampleBasis3DRat t.1).idx < 3 := by decide +kernel
  rw [lllStopTime_eq_iff]; refine ⟨?_, fun t ↦ ?_⟩ <;>
    rw [exampleBasis3D_eq_ratBasisToReal, ← three_fourths_cast, lllTrace_ratBasisToReal]
  exacts [lllRatTrace_exampleBasis3D_six_idx, hlt t]

/-- Running `3 / 4`-LLL on `exampleBasis3D` outputs `reducedExampleBasis3D`. -/
theorem lllOutput_exampleBasis3D :
    lllOutput (3 / 4) exampleBasis3D lllTerminates_exampleBasis3D = reducedExampleBasis3D := by
  have hb : (lllRatTrace (3 / 4) exampleBasis3DRat 6).basis = reducedExampleBasis3DRat := by
    ext j r; fin_cases j <;> fin_cases r <;> decide +kernel
  have hred : reducedExampleBasis3D = ratBasisToReal reducedExampleBasis3DRat := by
    ext j r; fin_cases j <;> fin_cases r <;>
      simp [reducedExampleBasis3DRat, reducedExampleBasis3D_apply]
  rw [lllOutput_eq_trace_of_idx_ge (T := 6), exampleBasis3D_eq_ratBasisToReal,
    ← three_fourths_cast, lllTrace_ratBasisToReal, hb, hred]
  rw [exampleBasis3D_eq_ratBasisToReal, ← three_fourths_cast, lllTrace_ratBasisToReal]
  exact lllRatTrace_exampleBasis3D_six_idx

end RationalMirror

end Papers.arxiv_2410_22196
