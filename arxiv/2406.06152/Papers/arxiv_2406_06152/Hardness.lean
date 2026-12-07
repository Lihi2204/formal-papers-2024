module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel
   Mendoza-Cadena, "On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation
   Problems", arXiv:2406.06152, https://arxiv.org/abs/2406.06152. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.ThreePartition.Defs
public import Papers.arxiv_2406_06152.AssignmentValuation

/-!
# Hardness Reductions for `Determine-Weight` and `Determine-Opt-Weight` (`arXiv:2406.06152`)

Formalizes the decision problem `Determine-Weight`, the optimization decision problems
`Determine-Opt-Weight` (under the $\ell_1$- and $\ell_\infty$-norms), and the exact many-one
reduction from `3-Partition` (Section 3.2, Theorem 3.3, and Corollary 3.4) under standard Lean
axioms:

- **Triangular grid indexing**: `triGridSize`, `triIdx`, `triIdx_lt_triGridSize`,
  `triIdx_injective`, `triSum`, `triCoord`.
- **`Determine-Weight` carrier and encodings**: `DetermineWeightInstance`,
  `DetermineWeightInstance.valFn`, `DetermineWeightInstance.toNatList`,
  `encodeUnaryDetermineWeight`, `encodeBinaryDetermineWeight`,
  `computableInPolyTime_unaryToBinary_determineWeight`, `determineWeightLanguage`.
- **Reduction from `3-Partition`** (Theorem 3.3): `threePartTargetRep`, `greedyVal`,
  `threePartTargetRep_valuation`, `greedyVal_le_bound`, `greedyValTable`,
  `threePartitionCoreDetermineWeight`, `threePartitionToDetermineWeight`,
  `threePartitionToDetermineWeight_mem_iff`.
- **`Determine-Opt-Weight` reduction** (Corollary 3.4): `DetermineOptWeightInstance`,
  `encodeUnaryDetermineOptWeight`, `encodeBinaryDetermineOptWeight`,
  `computableInPolyTime_unaryToBinary_determineOptWeight`, `determineOptWeightL1Language`,
  `determineOptWeightLinfLanguage`, `determineWeightToOptWeight`,
  `determineWeightToOptWeight_mem_L1_iff`, `determineWeightToOptWeight_mem_Linf_iff`.
-/

public section

namespace Papers.arxiv_2406_06152

/-! ### Triangular Grid Indexing -/

/-- Number of integer points $|T_\Phi| = (\Phi + 1)(\Phi + 2)/2$ in the triangular grid. -/
def triGridSize (Φ : ℕ) : ℕ :=
  (Φ + 1) * (Φ + 2) / 2

lemma triGridSize_def (Φ : ℕ) : triGridSize Φ = (Φ + 1) * (Φ + 2) / 2 := by rfl

/-- Bijective linear index of `(x₁, x₂) ∈ ℕ × ℕ` in diagonal-major order on $T_\Phi$. -/
def triIdx (x₁ x₂ : ℕ) : ℕ :=
  (x₁ + x₂) * (x₁ + x₂ + 1) / 2 + x₁

lemma triIdx_def (x₁ x₂ : ℕ) : triIdx x₁ x₂ = (x₁ + x₂) * (x₁ + x₂ + 1) / 2 + x₁ := by rfl

lemma triGridSize_zero : triGridSize 0 = 1 := by rfl

lemma triGridSize_succ (Φ : ℕ) : triGridSize (Φ + 1) = triGridSize Φ + (Φ + 2) := by
  simp only [triGridSize]
  have hev : 2 ∣ (Φ + 1) * (Φ + 2) := by
    rcases Nat.even_or_odd Φ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    · exact ⟨(m + 1) * (2 * m + 3), by ring⟩
  have h : (Φ + 2) * (Φ + 3) = (Φ + 1) * (Φ + 2) + 2 * (Φ + 2) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

lemma triGridSize_mono {a b : ℕ} (h : a ≤ b) : triGridSize a ≤ triGridSize b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [triGridSize_succ]; omega

lemma lt_triGridSize (Φ : ℕ) : Φ < triGridSize Φ := by
  induction Φ with
  | zero => decide
  | succ n ih => rw [triGridSize_succ]; omega

private lemma tri_div_two_mul_two (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  have h : 2 ∣ n * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (2 * m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  exact Nat.mul_div_cancel' h

private lemma tri_succ_eq (s : ℕ) : (s + 1) * (s + 2) / 2 = s * (s + 1) / 2 + (s + 1) := by
  have h1 := tri_div_two_mul_two s
  have h2 := tri_div_two_mul_two (s + 1)
  have h3 : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by ring
  omega

theorem triIdx_lt_triGridSize {Φ x₁ x₂ : ℕ} (h : x₁ + x₂ ≤ Φ) :
    triIdx x₁ x₂ < triGridSize Φ := by
  have hmono : triGridSize (x₁ + x₂) ≤ triGridSize Φ := triGridSize_mono h
  have hlt : triIdx x₁ x₂ < triGridSize (x₁ + x₂) := by
    rw [triIdx_def, triGridSize_def, tri_succ_eq]; omega
  exact lt_of_lt_of_le hlt hmono

theorem triIdx_injective : Function.Injective fun p : ℕ × ℕ ↦ triIdx p.1 p.2 := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
  simp only [triIdx] at h
  have ha := tri_div_two_mul_two (a₁ + a₂)
  have hb := tri_div_two_mul_two (b₁ + b₂)
  have hsum : a₁ + a₂ = b₁ + b₂ := by
    rcases lt_trichotomy (a₁ + a₂) (b₁ + b₂) with hlt | heq | hgt
    · have hle : a₁ + a₂ + 1 ≤ b₁ + b₂ := hlt
      have h1 : (a₁ + a₂) * (a₁ + a₂ + 1) / 2 + (a₁ + a₂ + 1) ≤
          (b₁ + b₂) * (b₁ + b₂ + 1) / 2 := by
        nlinarith
      omega
    · exact heq
    · have hle : b₁ + b₂ + 1 ≤ a₁ + a₂ := hgt
      have h1 : (b₁ + b₂) * (b₁ + b₂ + 1) / 2 + (b₁ + b₂ + 1) ≤
          (a₁ + a₂) * (a₁ + a₂ + 1) / 2 := by
        nlinarith
      omega
  have h1 : a₁ = b₁ := by rw [hsum] at h; omega
  exact Prod.ext h1 (by omega)

/-- Diagonal coordinate sum $x_1 + x_2$ recovered from triangular index `idx`. -/
def triSum (idx : ℕ) : ℕ :=
  ((List.range (idx + 1)).filter fun s ↦ decide ((s + 1) * (s + 2) / 2 ≤ idx)).length

/-- Inverse of `triIdx`: recovers `(x₁, x₂)` from triangular index `idx`. -/
def triCoord (idx : ℕ) : ℕ × ℕ :=
  let s := triSum idx
  let x₁ := idx - s * (s + 1) / 2
  (x₁, s - x₁)

private lemma filter_range_lt_length {n k : ℕ} (hk : k ≤ n) (p : ℕ → Bool)
    (hlo : ∀ t < k, p t = true) (hhi : ∀ t, k ≤ t → t < n → p t = false) :
    ((List.range n).filter p).length = k := by
  have hsplit : List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
    have hadd : ∀ a b, List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
      intro a b; induction b with
      | zero => simp
      | succ b ih =>
        rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
          List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    simpa [Nat.add_sub_cancel' hk] using hadd k (n - k)
  rw [hsplit, List.filter_append, List.length_append]
  have h1 : (List.range k).filter p = List.range k :=
    List.filter_eq_self.mpr fun t ht ↦ hlo t (List.mem_range.mp ht)
  have h2 : ((List.range (n - k)).map (k + ·)).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hj' := List.mem_range.mp hj
      simp [hhi (k + j) (by omega) (by omega)]
  rw [h1, h2]; simp

theorem triSum_triIdx (x₁ x₂ : ℕ) : triSum (triIdx x₁ x₂) = x₁ + x₂ := by
  unfold triSum
  set s := x₁ + x₂ with hs_def
  have hidx : triIdx x₁ x₂ = s * (s + 1) / 2 + x₁ := by rw [triIdx_def, hs_def]
  have hs_le : s ≤ triIdx x₁ x₂ + 1 := by
    rw [hidx]
    have h := tri_div_two_mul_two s
    nlinarith
  refine filter_range_lt_length hs_le _ (fun t ht ↦ ?_) (fun t ht _ ↦ ?_)
  · rw [decide_eq_true_iff, hidx]
    have h1 : 2 * ((t + 1) * (t + 2) / 2) = (t + 1) * (t + 2) := by
      simpa [Nat.add_assoc] using tri_div_two_mul_two (t + 1)
    have h2 := tri_div_two_mul_two s
    have ht1 : t + 1 ≤ s := ht
    nlinarith
  · rw [decide_eq_false_iff_not, hidx]
    have h1 : 2 * ((t + 1) * (t + 2) / 2) = (t + 1) * (t + 2) := by
      simpa [Nat.add_assoc] using tri_div_two_mul_two (t + 1)
    have h2 := tri_div_two_mul_two s
    have hx1 : x₁ ≤ s := by omega
    nlinarith

theorem triCoord_triIdx (x₁ x₂ : ℕ) : triCoord (triIdx x₁ x₂) = (x₁, x₂) := by
  simp only [triCoord, triSum_triIdx]
  rw [triIdx_def]
  ext <;> omega

/-! ### `Determine-Weight` Carrier, Encodings, and Language -/

/-- An explicit instance of `Determine-Weight`: total supply $\Phi$, agent supplies
$\varphi : [n] \to \mathbb{Z}_{> 0}$, and signed integer function table
$f(x) = \mathrm{valPos}[\mathrm{triIdx}(x)] - \mathrm{valNeg}[\mathrm{triIdx}(x)]$ on $T_\Phi$. -/
@[ext]
structure DetermineWeightInstance where
  /-- Total supply $\Phi$. -/
  totalSupply : ℕ
  /-- List of agent supplies $\varphi(0), \dots, \varphi(n - 1)$. -/
  supplies : List ℕ
  /-- Positive parts of function values on $T_\Phi$ indexed by `triIdx`. -/
  valPos : List ℕ
  /-- Negative parts of function values on $T_\Phi$ indexed by `triIdx`. -/
  valNeg : List ℕ
  deriving DecidableEq, Repr

namespace DetermineWeightInstance

/-- Function $f : \mathbb{Z}^2 \to \mathbb{R}$ decoded from the signed table on $T_\Phi$. -/
def valFn (I : DetermineWeightInstance) (x : ℤ × ℤ) : ℝ :=
  if 0 ≤ x.1 ∧ 0 ≤ x.2 then
    (I.valPos.getD (triIdx x.1.toNat x.2.toNat) 0 : ℝ) -
      (I.valNeg.getD (triIdx x.1.toNat x.2.toNat) 0 : ℝ)
  else 0

lemma valFn_nat (I : DetermineWeightInstance) (x₁ x₂ : ℕ) :
    I.valFn (x₁, x₂) =
      (I.valPos.getD (triIdx x₁ x₂) 0 : ℝ) - (I.valNeg.getD (triIdx x₁ x₂) 0 : ℝ) := by
  change (if 0 ≤ (x₁ : ℤ) ∧ 0 ≤ (x₂ : ℤ) then
      (I.valPos.getD (triIdx (x₁ : ℤ).toNat (x₂ : ℤ).toNat) 0 : ℝ) -
        (I.valNeg.getD (triIdx (x₁ : ℤ).toNat (x₂ : ℤ).toNat) 0 : ℝ)
    else 0) = _
  simp

/-- Flattened natural-number list representation of a `DetermineWeightInstance`. -/
def toNatList (I : DetermineWeightInstance) : List ℕ :=
  I.totalSupply :: I.supplies.length :: I.valPos.length :: (I.supplies ++ I.valPos ++ I.valNeg)

lemma toNatList_def (I : DetermineWeightInstance) :
    I.toNatList =
      I.totalSupply :: I.supplies.length :: I.valPos.length ::
        (I.supplies ++ I.valPos ++ I.valNeg) := by rfl

theorem toNatList_injective : Function.Injective toNatList := by
  rintro ⟨Φ₁, s₁, p₁, n₁⟩ ⟨Φ₂, s₂, p₂, n₂⟩ h
  simp only [toNatList, List.cons.injEq] at h
  obtain ⟨rfl, hslen, hplen, happ⟩ := h
  have h1 : s₁ = s₂ ∧ p₁ ++ n₁ = p₂ ++ n₂ := by
    rw [List.append_assoc, List.append_assoc] at happ
    exact (List.append_inj happ hslen)
  have h2 : p₁ = p₂ ∧ n₁ = n₂ := List.append_inj h1.2 hplen
  exact DetermineWeightInstance.ext rfl h1.1 h2.1 h2.2

/-- Well-formedness of a `DetermineWeightInstance`: $\Phi > 0$, strictly positive supplies summing
to $\Phi$, and table lengths matching $|T_\Phi|$. -/
def IsWellFormed (I : DetermineWeightInstance) : Prop :=
  0 < I.totalSupply ∧
  (∀ a ∈ I.supplies, 0 < a) ∧
  I.supplies.sum = I.totalSupply ∧
  I.valPos.length = triGridSize I.totalSupply ∧
  I.valNeg.length = triGridSize I.totalSupply

lemma isWellFormed_def (I : DetermineWeightInstance) :
    I.IsWellFormed =
      (0 < I.totalSupply ∧
        (∀ a ∈ I.supplies, 0 < a) ∧
        I.supplies.sum = I.totalSupply ∧
        I.valPos.length = triGridSize I.totalSupply ∧
        I.valNeg.length = triGridSize I.totalSupply) := by rfl

/-- Construct the `AssignmentRep` determined by `I.supplies` and weight vector `w`. -/
def mkRep (I : DetermineWeightInstance) (hpos : ∀ a ∈ I.supplies, 0 < a)
    (w : Fin I.supplies.length → ℝ × ℝ) : AssignmentRep where
  numAgents := I.supplies.length
  weights := w
  supply := fun i ↦ I.supplies[i.1]
  supply_pos := fun i ↦ hpos _ (List.getElem_mem i.2)

lemma mkRep_totalSupply (I : DetermineWeightInstance) (hpos : ∀ a ∈ I.supplies, 0 < a)
    (w : Fin I.supplies.length → ℝ × ℝ) :
    (I.mkRep hpos w).totalSupply = I.supplies.sum := by
  rw [AssignmentRep.totalSupply_def]
  change (∑ i : Fin I.supplies.length, I.supplies[i.1]) = I.supplies.sum
  have hfun : (∑ i : Fin I.supplies.length, I.supplies[i.1]) =
      ∑ i : Fin I.supplies.length, I.supplies.getD i.1 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [List.getD_eq_getElem?_getD]
  rw [hfun, Fin.sum_univ_eq_sum_range (fun k ↦ I.supplies.getD k 0)]
  clear hpos w hfun
  induction I.supplies with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, List.getD_cons_zero]
    simp only [List.getD_cons_succ, ih]; omega

lemma mkRep_setTypeIndex_maximizerFinset (I : DetermineWeightInstance)
    (hpos : ∀ a ∈ I.supplies, 0 < a) (w : Fin I.supplies.length → ℝ × ℝ) (p : ℝ × ℝ) :
    setTypeIndex (maximizerFinset ((I.mkRep hpos w).totalSupply : ℤ)
      (I.mkRep hpos w).valuation p) =
      ∑ i : Fin I.supplies.length, if p = w i then (I.supplies[i.1] : ℤ) else 0 :=
  (I.mkRep hpos w).setTypeIndex_maximizerFinset p

/-- Existence of a weight function $w : V \times \{1, 2\} \to \mathbb{R}$ such that
$(G, w, \varphi)$ represents `I.valFn` on $T_\Phi$. -/
def HasWeightRep (I : DetermineWeightInstance) : Prop :=
  ∃ (hpos : ∀ a ∈ I.supplies, 0 < a) (w : Fin I.supplies.length → ℝ × ℝ),
    ∀ x ∈ triangleGrid (I.totalSupply : ℤ), I.valFn x = (I.mkRep hpos w).valuation x

lemma hasWeightRep_def (I : DetermineWeightInstance) :
    I.HasWeightRep =
      (∃ (hpos : ∀ a ∈ I.supplies, 0 < a) (w : Fin I.supplies.length → ℝ × ℝ),
        ∀ x ∈ triangleGrid (I.totalSupply : ℤ), I.valFn x = (I.mkRep hpos w).valuation x) := by rfl

end DetermineWeightInstance

/-- Prefix-free unary encoding of `DetermineWeightInstance`. -/
def encodeUnaryDetermineWeight (I : DetermineWeightInstance) : List Bool :=
  Computability.encodeUnaryNatList I.toNatList

lemma encodeUnaryDetermineWeight_def (I : DetermineWeightInstance) :
    encodeUnaryDetermineWeight I = Computability.encodeUnaryNatList I.toNatList := by rfl

/-- Compact binary encoding of `DetermineWeightInstance`. -/
def encodeBinaryDetermineWeight (I : DetermineWeightInstance) : List Bool :=
  Computability.encodeBinaryNatList I.toNatList

lemma encodeBinaryDetermineWeight_def (I : DetermineWeightInstance) :
    encodeBinaryDetermineWeight I = Computability.encodeBinaryNatList I.toNatList := by rfl

theorem encodeUnaryDetermineWeight_injective : Function.Injective encodeUnaryDetermineWeight :=
  Computability.encodeUnaryNatList_injective.comp DetermineWeightInstance.toNatList_injective

theorem encodeBinaryDetermineWeight_injective : Function.Injective encodeBinaryDetermineWeight :=
  Computability.encodeBinaryNatList_injective.comp DetermineWeightInstance.toNatList_injective

/-- Polynomial-time unary-to-binary conversion for `DetermineWeightInstance`. -/
theorem computableInPolyTime_unaryToBinary_determineWeight :
    Computability.ComputableInPolyTime encodeUnaryDetermineWeight
      encodeBinaryDetermineWeight id := by
  rcases Computability.computableInPolyTime_iff.mp
      Computability.computableInPolyTime_unaryToBinaryNatList with ⟨M⟩
  exact Computability.computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ M.outputsFun I.toNatList }⟩

/-- Decision language for `Determine-Weight`. -/
def determineWeightLanguage : Set DetermineWeightInstance :=
  {I | I.IsWellFormed ∧ I.HasWeightRep}

@[simp] lemma mem_determineWeightLanguage_iff {I : DetermineWeightInstance} :
    I ∈ determineWeightLanguage ↔ I.IsWellFormed ∧ I.HasWeightRep := by rfl

/-- Every Yes-instance of `Determine-Weight` defines a bivariate multi-unit assignment valuation. -/
theorem isAssignmentValuation_of_mem_determineWeightLanguage {I : DetermineWeightInstance}
    (h : I ∈ determineWeightLanguage) :
    IsAssignmentValuation (I.totalSupply : ℤ) I.valFn := by
  obtain ⟨hwf, hpos, w, heq⟩ := h
  rw [isAssignmentValuation_def]
  refine ⟨I.mkRep hpos w, ?_, heq⟩
  rw [I.mkRep_totalSupply hpos w, hwf.2.2.1]

/-- Concrete trivial Yes-instance of `Determine-Weight` with $\Phi = 1$, $\varphi = [1]$, and
$f = 0$. -/
def yesWitnessDetermineWeight : DetermineWeightInstance :=
  ⟨1, [1], [0, 0, 0], [0, 0, 0]⟩

/-- Concrete well-formed No-instance of `Determine-Weight` with $\Phi = 1$, $\varphi = [1]$,
$f(0, 0) = 1 \neq 0$. -/
def noWitnessDetermineWeight : DetermineWeightInstance :=
  ⟨1, [1], [1, 0, 0], [0, 0, 0]⟩

theorem yesWitnessDetermineWeight_mem : yesWitnessDetermineWeight ∈ determineWeightLanguage := by
  have hwf : yesWitnessDetermineWeight.IsWellFormed := by
    refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨hwf, hwf.2.1, fun _ ↦ (0, 0), fun x hx ↦ ?_⟩
  have hval0 : yesWitnessDetermineWeight.valFn x = 0 := by
    rw [mem_triangleGrid_iff] at hx
    simp only [yesWitnessDetermineWeight] at hx
    simp only [DetermineWeightInstance.valFn, hx.1, hx.2.1, and_self, ↓reduceIte,
      yesWitnessDetermineWeight]
    have hlt : triIdx x.1.toNat x.2.toNat < 3 := by
      have := triIdx_lt_triGridSize (Φ := 1) (x₁ := x.1.toNat) (x₂ := x.2.toNat) (by omega)
      simpa [triGridSize] using this
    interval_cases (triIdx x.1.toNat x.2.toNat) <;> simp
  have hrep0 : (yesWitnessDetermineWeight.mkRep hwf.2.1 (fun _ ↦ (0, 0))).valuation x = 0 := by
    have hx' : x ∈ triangleGrid
        ((yesWitnessDetermineWeight.mkRep hwf.2.1 (fun _ ↦ (0, 0))).totalSupply : ℤ) := by
      rw [yesWitnessDetermineWeight.mkRep_totalSupply]; simpa [yesWitnessDetermineWeight] using hx
    obtain ⟨y, _, hyval⟩ :=
      (yesWitnessDetermineWeight.mkRep hwf.2.1 (fun _ ↦ (0, 0))).exists_optimal_alloc hx'
    rw [← hyval, AssignmentRep.allocWeight_def]
    simp [DetermineWeightInstance.mkRep]
  rw [hval0, hrep0]

theorem noWitnessDetermineWeight_not_mem : noWitnessDetermineWeight ∉ determineWeightLanguage := by
  intro hmem
  have hf := isAssignmentValuation_of_mem_determineWeightLanguage hmem
  have h0 := hf.val_zero
  have h1 : noWitnessDetermineWeight.valFn (0, 0) = 1 := by
    simp [DetermineWeightInstance.valFn, noWitnessDetermineWeight, triIdx]
  linarith

private lemma prefixSplit {m : ℕ} (c : Fin m → ℕ) (a b : ℕ) (hsum : ∑ i : Fin m, c i = a + b) :
    ∃ y : Fin m → ℕ × ℕ,
      (∑ i : Fin m, (y i).1) = a ∧ (∑ i : Fin m, (y i).2) = b ∧
      ∀ i : Fin m, (y i).1 + (y i).2 = c i := by
  induction m generalizing a b with
  | zero =>
    simp at hsum
    exact ⟨fun i ↦ i.elim0, by simp; omega, by simp; omega, fun i ↦ i.elim0⟩
  | succ m ih =>
    rw [Fin.sum_univ_succ] at hsum
    let a0 := min (c 0) a
    let b0 := c 0 - a0
    obtain ⟨y', hy1, hy2, hyc⟩ := ih (fun j ↦ c j.succ) (a - a0) (b - b0) (by omega)
    refine ⟨Fin.cases (a0, b0) y', ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, hy1]; omega
    · rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, hy2]; omega
    · intro i; refine Fin.cases (by simp; omega) (fun j ↦ hyc j) i

/-! ### Reduction from `3-Partition` (Theorem 3.3) -/

/-- Target representation $(G', w', \varphi')$ for the `3-Partition` reduction: $k$ agents with
weights $w'(j, 1) = w'(j, 2) = j + 1$ and uniform supply $\varphi'(j) = T$. -/
def threePartTargetRep (k T : ℕ) (hT : 0 < T) : AssignmentRep where
  numAgents := k
  weights := fun j ↦ ((j.1 + 1 : ℝ), (j.1 + 1 : ℝ))
  supply := fun _ ↦ T
  supply_pos := fun _ ↦ hT

lemma threePartTargetRep_totalSupply (k T : ℕ) (hT : 0 < T) :
    (threePartTargetRep k T hT).totalSupply = k * T := by
  rw [AssignmentRep.totalSupply_def]
  change (∑ _ : Fin k, T) = k * T
  simp

/-- Closed-form greedy value of `(threePartTargetRep k T hT).valuation (x₁, x₂)` as a function
of $s = x_1 + x_2$: the top $q = \lfloor s / T \rfloor$ agents contribute $T$ units each and
agent $k - q - 1$ contributes $r = s \bmod T$ units. -/
def greedyVal (k T s : ℕ) : ℕ :=
  let q := s / T
  let r := s % T
  T * (q * (2 * k + 1 - q) / 2) + r * (k - q)

lemma greedyVal_def (k T s : ℕ) :
    greedyVal k T s =
      T * ((s / T) * (2 * k + 1 - s / T) / 2) + (s % T) * (k - s / T) := by rfl

private lemma two_dvd_greedy_num (k q : ℕ) (hq : q ≤ k) :
    2 ∣ q * (2 * k + 1 - q) := by
  rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (2 * k + 1 - (m + m)), by ring⟩
  · have h1 : 2 * k + 1 - (2 * m + 1) = 2 * (k - m) := by omega
    rw [h1]
    exact ⟨(2 * m + 1) * (k - m), by ring⟩

private lemma greedyVal_sum_gains (k T q : ℕ) (hq : q ≤ k) :
    (∑ j : Fin k, (T : ℝ) *
      agentMaxGain (((j.1 + 1 : ℝ), (j.1 + 1 : ℝ))) (((k - q : ℕ) : ℝ), ((k - q : ℕ) : ℝ))) =
    (T : ℝ) * ((q * (q + 1) / 2 : ℕ) : ℝ) := by
  have hterm : ∀ j : Fin k,
      agentMaxGain (((j.1 + 1 : ℝ), (j.1 + 1 : ℝ))) (((k - q : ℕ) : ℝ), ((k - q : ℕ) : ℝ)) =
        (((j.1 + 1) - (k - q) : ℕ) : ℝ) := fun j ↦ by
    rw [agentMaxGain_def, max_self]
    by_cases hj : k - q ≤ j.1 + 1
    · have hsub : ((j.1 + 1 : ℝ) - ((k - q : ℕ) : ℝ)) = (((j.1 + 1 - (k - q) : ℕ) : ℝ)) := by
        rw [Nat.cast_sub hj]; push_cast; ring
      rw [hsub, max_eq_right (Nat.cast_nonneg _)]
    · have hle : (j.1 + 1 : ℝ) - ((k - q : ℕ) : ℝ) ≤ 0 := by
        have : j.1 + 1 ≤ k - q := by omega
        have : (j.1 + 1 : ℝ) ≤ ((k - q : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      rw [max_eq_left hle, Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
  simp_rw [hterm, ← Finset.mul_sum, ← Nat.cast_sum]
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (j + 1) - (k - q))]
  have hsum : ∀ n a : ℕ, a ≤ n →
      (∑ j ∈ Finset.range n, (j + 1 - a)) = (n - a) * (n - a + 1) / 2 := by
    intro n a han
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      by_cases hna : a ≤ n
      · rw [ih hna]
        have h1 : n + 1 - a = (n - a) + 1 := by omega
        rw [h1, tri_succ_eq]
      · have ha : a = n + 1 := by omega
        subst ha
        have h0 : ∑ j ∈ Finset.range n, (j + 1 - (n + 1)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by have := Finset.mem_range.mp hj; omega
        rw [h0]; simp
  simpa [show k - (k - q) = q by omega] using hsum k (k - q) (by omega)

private lemma greedyVal_real_identity (k T s : ℕ) (hs : s ≤ k * T) :
    let q := s / T
    (T : ℝ) * ((q * (q + 1) / 2 : ℕ) : ℝ) + ((k - q : ℕ) : ℝ) * (s : ℝ) =
      (greedyVal k T s : ℝ) := by
  intro q
  set r := s % T
  have hq : q ≤ k := Nat.div_le_of_le_mul (by rwa [mul_comm])
  have hs_eq : s = q * T + r := (Nat.div_add_mod' s T).symm
  have h1 : 2 * (q * (q + 1) / 2) = q * (q + 1) := tri_div_two_mul_two q
  have h2 : 2 * (q * (2 * k + 1 - q) / 2) = q * (2 * k + 1 - q) :=
    Nat.mul_div_cancel' (two_dvd_greedy_num k q hq)
  have hnat : T * (q * (q + 1) / 2) + (k - q) * s = greedyVal k T s := by
    rw [greedyVal_def]
    change T * (q * (q + 1) / 2) + (k - q) * s = T * (q * (2 * k + 1 - q) / 2) + r * (k - q)
    have hmul : q * (q + 1) / 2 + (k - q) * q = q * (2 * k + 1 - q) / 2 := by
      have hsub : q * (2 * k + 1 - q) = q * (q + 1) + 2 * ((k - q) * q) := by
        zify [hq, show q ≤ 2 * k + 1 by omega]; ring
      omega
    calc T * (q * (q + 1) / 2) + (k - q) * s
        = T * (q * (q + 1) / 2) + (k - q) * (q * T + r) := by rw [← hs_eq]
      _ = T * (q * (q + 1) / 2 + (k - q) * q) + r * (k - q) := by ring
      _ = T * (q * (2 * k + 1 - q) / 2) + r * (k - q) := by rw [hmul]
  exact_mod_cast hnat

private def greedyCap (k T s : ℕ) (j : Fin k) : ℕ :=
  let q := s / T
  let r := s % T
  if k - q ≤ j.1 then T
  else if j.1 + 1 = k - q then r
  else 0

private lemma greedyCap_le (k T s : ℕ) (hT : 0 < T) (j : Fin k) :
    greedyCap k T s j ≤ T := by
  unfold greedyCap
  dsimp only
  split_ifs
  · exact le_rfl
  · exact (Nat.mod_lt s hT).le
  · exact Nat.zero_le T

private lemma greedyCap_sum (k T s : ℕ) (hs : s ≤ k * T) :
    (∑ j : Fin k, greedyCap k T s j) = s := by
  simp only [greedyCap]
  set q := s / T with hq_def
  set r := s % T with hr_def
  have hq : q ≤ k := Nat.div_le_of_le_mul (by rwa [mul_comm])
  have hs_eq : s = q * T + r := (Nat.div_add_mod' s T).symm
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if k - q ≤ j then T else if j + 1 = k - q then r else 0)]
  have hsplit : ∀ (n m : ℕ), m ≤ n →
      (∑ j ∈ Finset.range n, if m ≤ j then T else if j + 1 = m then r else 0) =
        (n - m) * T + if 0 < m then r else 0 := by
    intro n
    induction n with
    | zero =>
      intro m hm
      have : m = 0 := by omega
      subst this; simp
    | succ n ih =>
      intro m hm
      rw [Finset.sum_range_succ]
      by_cases hmn : m ≤ n
      · rw [ih m hmn]
        simp only [hmn, ↓reduceIte]
        have : n + 1 - m = (n - m) + 1 := by omega
        rw [this]; ring
      · have hm_eq : m = n + 1 := by omega
        subst hm_eq
        have h0 : ∑ j ∈ Finset.range n,
            (if n + 1 ≤ j then T else if j + 1 = n + 1 then r else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by have := Finset.mem_range.mp hj; split_ifs <;> omega
        rw [h0]; simp
  rw [hsplit k (k - q) (Nat.sub_le k q), Nat.sub_sub_self hq]
  by_cases hqk : q = k
  · have hr0 : r = 0 := by
      have hdiv : s / T = k := hq_def ▸ hqk
      have := Nat.div_add_mod' s T
      rw [hdiv] at this
      omega
    simp [hs_eq, hqk, hr0]
  · have hpos : 0 < k - q := by omega
    simp [hpos, hs_eq]

private lemma greedyCap_weighted_sum (k T s : ℕ) (hs : s ≤ k * T) :
    (∑ j : Fin k, (j.1 + 1) * greedyCap k T s j) = greedyVal k T s := by
  simp only [greedyCap]
  set q := s / T
  set r := s % T
  have hq : q ≤ k := Nat.div_le_of_le_mul (by rwa [mul_comm])
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (j + 1) *
    (if k - q ≤ j then T else if j + 1 = k - q then r else 0))]
  have haux : ∀ (n m : ℕ), m ≤ n →
      (∑ j ∈ Finset.range n, (j + 1) * (if m ≤ j then T else if j + 1 = m then r else 0)) =
        T * ((n - m) * (2 * n + 1 - (n - m)) / 2) + (if 0 < m then r * m else 0) := by
    intro n
    induction n with
    | zero =>
      intro m hm
      have : m = 0 := by omega
      subst this; simp
    | succ n ih =>
      intro m hm
      rw [Finset.sum_range_succ]
      by_cases hmn : m ≤ n
      · rw [ih m hmn]
        simp only [hmn, ↓reduceIte]
        have h1 := Nat.mul_div_cancel' (two_dvd_greedy_num n (n - m) (by omega))
        have h2 := Nat.mul_div_cancel' (two_dvd_greedy_num (n + 1) (n + 1 - m) (by omega))
        have hstep : (n - m) * (2 * n + 1 - (n - m)) / 2 + (n + 1) =
            (n + 1 - m) * (2 * (n + 1) + 1 - (n + 1 - m)) / 2 := by
          have : (n + 1 - m) * (2 * (n + 1) + 1 - (n + 1 - m)) =
              (n - m) * (2 * n + 1 - (n - m)) + 2 * (n + 1) := by
            zify [hmn, show m ≤ n + 1 by omega, show n - m ≤ 2 * n + 1 by omega,
              show n + 1 - m ≤ 2 * (n + 1) + 1 by omega]; ring
          omega
        rw [← hstep]; ring
      · have hm_eq : m = n + 1 := by omega
        subst hm_eq
        have h0 : ∑ j ∈ Finset.range n,
            (j + 1) * (if n + 1 ≤ j then T else if j + 1 = n + 1 then r else 0) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by have := Finset.mem_range.mp hj; split_ifs <;> omega
        rw [h0]; simp [mul_comm]
  rw [haux k (k - q) (Nat.sub_le k q), Nat.sub_sub_self hq, greedyVal_def]
  change T * (q * (2 * k + 1 - q) / 2) + (if 0 < k - q then r * (k - q) else 0) =
    T * (q * (2 * k + 1 - q) / 2) + r * (k - q)
  by_cases hpos : 0 < k - q
  · simp [hpos]
  · have : k - q = 0 := by omega
    simp [this]

/-- Exact closed-form evaluation of the target assignment valuation. -/
theorem threePartTargetRep_valuation (k T : ℕ) (hT : 0 < T) {x : ℤ × ℤ}
    (hx : x ∈ triangleGrid ((k * T : ℕ) : ℤ)) :
    (threePartTargetRep k T hT).valuation x = (greedyVal k T (x.1.toNat + x.2.toNat) : ℝ) := by
  have hRtot : (threePartTargetRep k T hT).totalSupply = k * T :=
    threePartTargetRep_totalSupply k T hT
  rw [mem_triangleGrid_iff] at hx
  let x₁ := x.1.toNat
  let x₂ := x.2.toNat
  let s := x₁ + x₂
  have hs : s ≤ k * T := by omega
  have hq : s / T ≤ k := Nat.div_le_of_le_mul (by rwa [mul_comm])
  refine le_antisymm ?_ ?_
  · let p : ℝ × ℝ := (((k - s / T : ℕ) : ℝ), ((k - s / T : ℕ) : ℝ))
    have hle := (threePartTargetRep k T hT).tiltedVal_le_sum_agentMaxGain p
      (hRtot.symm ▸ (mem_triangleGrid_iff.mpr hx))
    rw [tiltedVal_def, slopePair_def] at hle
    have hgains : (∑ j : Fin (threePartTargetRep k T hT).numAgents,
        ((threePartTargetRep k T hT).supply j : ℝ) *
          agentMaxGain ((threePartTargetRep k T hT).weights j) p) =
        (T : ℝ) * (((s / T) * (s / T + 1) / 2 : ℕ) : ℝ) :=
      greedyVal_sum_gains k T (s / T) hq
    have hpx : ((k - s / T : ℕ) : ℝ) * (x.1 : ℝ) + ((k - s / T : ℕ) : ℝ) * (x.2 : ℝ) =
        ((k - s / T : ℕ) : ℝ) * (s : ℝ) := by
      have hc : (x.1 : ℝ) + (x.2 : ℝ) = (s : ℝ) := by
        have h1 : (x₁ : ℤ) = x.1 := Int.toNat_of_nonneg hx.1
        have h2 : (x₂ : ℤ) = x.2 := Int.toNat_of_nonneg hx.2.1
        exact_mod_cast (by omega : x.1 + x.2 = (s : ℤ))
      rw [← mul_add, hc]
    have hid := greedyVal_real_identity k T s hs
    dsimp only at hid
    linarith
  · obtain ⟨y, hy1, hy2, hyc⟩ := prefixSplit (greedyCap k T s) x₁ x₂ (greedyCap_sum k T s hs)
    let y' : Fin (threePartTargetRep k T hT).numAgents → ℕ × ℕ := y
    have hfeas : (threePartTargetRep k T hT).IsFeasibleAlloc x y' := by
      rw [AssignmentRep.isFeasibleAlloc_def]
      refine ⟨?_, ?_, fun j ↦ (hyc j).le.trans (greedyCap_le k T s hT j)⟩
      · rw [← Nat.cast_sum]
        change ((∑ i : Fin k, (y i).1 : ℕ) : ℤ) = x.1
        rw [hy1]; exact Int.toNat_of_nonneg hx.1
      · rw [← Nat.cast_sum]
        change ((∑ i : Fin k, (y i).2 : ℕ) : ℤ) = x.2
        rw [hy2]; exact Int.toNat_of_nonneg hx.2.1
    have hwt : (threePartTargetRep k T hT).allocWeight y' = (greedyVal k T s : ℝ) := by
      rw [AssignmentRep.allocWeight_def, ← greedyCap_weighted_sum k T s hs]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcj : ((y j).1 : ℝ) + ((y j).2 : ℝ) = (greedyCap k T s j : ℝ) := by
        exact_mod_cast hyc j
      change ((j.1 : ℝ) + 1) * ((y j).1 : ℝ) + ((j.1 : ℝ) + 1) * ((y j).2 : ℝ) = _
      rw [← mul_add, hcj]
    exact hwt ▸ (threePartTargetRep k T hT).allocWeight_le_valuation hfeas

/-- Polynomial value bound on `greedyVal`: $f(x) \le (k + 1)(k T)$ for all $x \in T_{kT}$. -/
theorem greedyVal_le_bound {k T s : ℕ} (hT : 0 < T) (hs : s ≤ k * T) :
    greedyVal k T s ≤ (k + 1) * (k * T) := by
  rw [greedyVal_def]
  set q := s / T with hq_def
  set r := s % T with hr_def
  have hq : q ≤ k := Nat.div_le_of_le_mul (by rwa [mul_comm])
  have hr : r < T := Nat.mod_lt s hT
  have hdiv : q * (2 * k + 1 - q) / 2 ≤ k * (k + 1) / 2 := by
    have h1 := Nat.mul_div_cancel' (two_dvd_greedy_num k q hq)
    have h2 := tri_div_two_mul_two k
    have hineq : q * (2 * k + 1 - q) ≤ k * (k + 1) := by
      zify [hq, show q ≤ 2 * k + 1 by omega]
      nlinarith
    omega
  have htri : k * (k + 1) / 2 ≤ k * (k + 1) := Nat.div_le_self _ 2
  by_cases hqk : q = k
  · have hr0 : r = 0 := by
      have hdiv_eq : s / T = k := hq_def ▸ hqk
      have := Nat.div_add_mod' s T
      rw [hdiv_eq] at this
      omega
    rw [hr0, zero_mul, add_zero]
    calc T * (q * (2 * k + 1 - q) / 2)
        ≤ T * (k * (k + 1)) := Nat.mul_le_mul_left T (hdiv.trans htri)
      _ = (k + 1) * (k * T) := by ring
  · have hqlt : q + 1 ≤ k := by omega
    have hsum : q * (2 * k + 1 - q) / 2 + (k - q) ≤ k * (k + 1) := by
      have h1 := Nat.mul_div_cancel' (two_dvd_greedy_num k q hq)
      have h2 : q * (2 * k + 1 - q) + 2 * (k - q) ≤ 2 * (k * (k + 1)) := by
        zify [hq, show q ≤ 2 * k + 1 by omega]
        nlinarith
      omega
    calc T * (q * (2 * k + 1 - q) / 2) + r * (k - q)
        ≤ T * (q * (2 * k + 1 - q) / 2) + T * (k - q) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hr.le) _
      _ = T * (q * (2 * k + 1 - q) / 2 + (k - q)) := by ring
      _ ≤ T * (k * (k + 1)) := Nat.mul_le_mul_left T hsum
      _ = (k + 1) * (k * T) := by ring

/-- Explicit flat value table for `(threePartTargetRep k T hT).valuation` on $T_{kT}$ in
diagonal-major (`triIdx`) order. -/
def greedyValTable (k T : ℕ) : List ℕ :=
  (List.range (k * T + 1)).flatMap fun s ↦ List.replicate (s + 1) (greedyVal k T s)

lemma greedyValTable_def (k T : ℕ) :
    greedyValTable k T =
      (List.range (k * T + 1)).flatMap fun s ↦ List.replicate (s + 1) (greedyVal k T s) := by rfl

theorem length_greedyValTable (k T : ℕ) :
    (greedyValTable k T).length = triGridSize (k * T) := by
  have haux : ∀ n : ℕ, ((List.range (n + 1)).flatMap fun s ↦
      List.replicate (s + 1) (greedyVal k T s)).length = triGridSize n := by
    intro n; induction n with
    | zero => simp [triGridSize]
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_replicate, triGridSize_succ]
  exact haux (k * T)

theorem getD_greedyValTable (k T x₁ x₂ : ℕ) (h : x₁ + x₂ ≤ k * T) :
    (greedyValTable k T).getD (triIdx x₁ x₂) 0 = greedyVal k T (x₁ + x₂) := by
  have haux : ∀ (n : ℕ), x₁ + x₂ ≤ n →
      ((List.range (n + 1)).flatMap fun s ↦
        List.replicate (s + 1) (greedyVal k T s)).getD (triIdx x₁ x₂) 0 =
      greedyVal k T (x₁ + x₂) := by
    intro n hn
    induction n with
    | zero =>
      have hx1 : x₁ = 0 := by omega
      have hx2 : x₂ = 0 := by omega
      subst hx1; subst hx2; simp [triIdx]
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      have hlen : ((List.range (n + 1)).flatMap fun s ↦
          List.replicate (s + 1) (greedyVal k T s)).length = triGridSize n := by
        clear ih hn
        induction n with
        | zero => simp [triGridSize]
        | succ m ihm =>
          rw [List.range_succ, List.flatMap_append, List.length_append, ihm, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.length_replicate, triGridSize_succ]
      by_cases hle : x₁ + x₂ ≤ n
      · have hlt : triIdx x₁ x₂ < triGridSize n := triIdx_lt_triGridSize hle
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen.symm ▸ hlt),
          ← List.getD_eq_getElem?_getD]
        exact ih hle
      · have heq : x₁ + x₂ = n + 1 := by omega
        have hidx_eq : triIdx x₁ x₂ = triGridSize n + x₁ := by
          rw [triIdx_def, triGridSize_def, heq]
        have hx1_lt : x₁ < n + 2 := by omega
        rw [hidx_eq, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : ((List.range (n + 1)).flatMap _).length ≤
            triGridSize n + x₁),
          hlen, Nat.add_sub_cancel_left, List.getElem?_replicate]
        simp [hx1_lt, heq]
  exact haux (k * T) h

/-- Core reduction instance constructed from a well-formed `ThreePartitionInstance` with
`0 < I.numTriples`. -/
def threePartitionCoreDetermineWeight (I : Computability.ThreePartitionInstance) :
    DetermineWeightInstance where
  totalSupply := I.numTriples * I.bound
  supplies := I.items
  valPos := greedyValTable I.numTriples I.bound
  valNeg := List.replicate (triGridSize (I.numTriples * I.bound)) 0

lemma threePartitionCoreDetermineWeight_def (I : Computability.ThreePartitionInstance) :
    threePartitionCoreDetermineWeight I =
      ⟨I.numTriples * I.bound, I.items, greedyValTable I.numTriples I.bound,
        List.replicate (triGridSize (I.numTriples * I.bound)) 0⟩ := by rfl

/-- Total polynomial-time many-one reduction from `3-Partition` to `Determine-Weight`. -/
def threePartitionToDetermineWeight (I : Computability.ThreePartitionInstance) :
    DetermineWeightInstance :=
  if I.IsWellFormed then
    if I.numTriples = 0 then yesWitnessDetermineWeight
    else threePartitionCoreDetermineWeight I
  else noWitnessDetermineWeight

lemma threePartitionToDetermineWeight_def (I : Computability.ThreePartitionInstance) :
    threePartitionToDetermineWeight I =
      if I.IsWellFormed then
        if I.numTriples = 0 then yesWitnessDetermineWeight
        else threePartitionCoreDetermineWeight I
      else noWitnessDetermineWeight := by rfl

/-- Exact many-one reduction equivalence from `3-Partition` to `Determine-Weight`:
`threePartitionToDetermineWeight I ∈ determineWeightLanguage ↔ I ∈ threePartitionLanguage`. -/
theorem threePartitionToDetermineWeight_mem_iff (I : Computability.ThreePartitionInstance) :
    threePartitionToDetermineWeight I ∈ determineWeightLanguage ↔
      I ∈ Computability.threePartitionLanguage := by
  rw [threePartitionToDetermineWeight_def]
  by_cases hwf : I.IsWellFormed
  · simp only [hwf, ↓reduceIte]
    by_cases hm0 : I.numTriples = 0
    · simp only [hm0, ↓reduceIte]
      refine ⟨fun _ ↦ ⟨hwf, fun i ↦ (by rw [hwf.1, hm0] at i; exact i.elim0), fun j ↦
          (by rw [hm0] at j; exact j.elim0)⟩, fun _ ↦ yesWitnessDetermineWeight_mem⟩
    · simp only [hm0, ↓reduceIte]
      have hmpos : 0 < I.numTriples := Nat.pos_of_ne_zero hm0
      have hlen_pos : 0 < I.items.length := by rw [hwf.1]; omega
      have hTpos : 0 < I.bound := by
        have h0 := hwf.2.1 (I.items[0]'hlen_pos) (List.getElem_mem hlen_pos); omega
      have hΦpos : 0 < I.numTriples * I.bound := Nat.mul_pos hmpos hTpos
      let J := threePartitionCoreDetermineWeight I
      let R' := threePartTargetRep I.numTriples I.bound hTpos
      have hJwf : J.IsWellFormed := by
        refine ⟨hΦpos, fun a ha ↦ (hwf.2.1 a ha).1, hwf.2.2,
          length_greedyValTable I.numTriples I.bound, List.length_replicate⟩
      have hJval : ∀ x ∈ triangleGrid ((I.numTriples * I.bound : ℕ) : ℤ),
          J.valFn x = R'.valuation x := fun x hx ↦ by
        rw [threePartTargetRep_valuation I.numTriples I.bound hTpos hx]
        rw [mem_triangleGrid_iff] at hx
        simp only [DetermineWeightInstance.valFn, hx.1, hx.2.1, and_self, ↓reduceIte, J,
          threePartitionCoreDetermineWeight]
        rw [getD_greedyValTable I.numTriples I.bound x.1.toNat x.2.toNat (by omega)]
        have hneg0 : (List.replicate (triGridSize (I.numTriples * I.bound)) 0).getD
            (triIdx x.1.toNat x.2.toNat) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD]
          cases hq : (List.replicate (triGridSize (I.numTriples * I.bound)) 0)[
              triIdx x.1.toNat x.2.toNat]? with
          | none => rfl
          | some v => exact List.eq_of_mem_replicate (List.mem_of_getElem? hq)
        rw [hneg0]; simp
      constructor
      · -- Forward: a weight representation for `J` yields a 3-partition solution for `I`
        rintro ⟨_, hpos, w, hweq⟩
        let R := J.mkRep hpos w
        have hRtot : R.totalSupply = I.numTriples * I.bound := by
          rw [J.mkRep_totalSupply hpos w]; exact hwf.2.2
        have hR'tot : R'.totalSupply = I.numTriples * I.bound :=
          threePartTargetRep_totalSupply I.numTriples I.bound hTpos
        have hmax_eq : ∀ p : ℝ × ℝ,
            maximizerFinset (R.totalSupply : ℤ) R.valuation p =
              maximizerFinset (R'.totalSupply : ℤ) R'.valuation p := fun p ↦ by
          rw [hRtot, hR'tot]
          ext x
          simp only [mem_maximizerFinset_iff]
          constructor <;> rintro ⟨hx, hmax⟩ <;> refine ⟨hx, fun y hy ↦ ?_⟩
          · have h1 := hmax y hy
            rw [tiltedVal_def, tiltedVal_def] at h1 ⊢
            rw [← hJval x hx, ← hJval y hy, hweq x hx, hweq y hy]; exact h1
          · have h1 := hmax y hy
            rw [tiltedVal_def, tiltedVal_def] at h1 ⊢
            rw [← hweq x hx, ← hweq y hy, hJval x hx, hJval y hy]; exact h1
        have htype_eq : ∀ p : ℝ × ℝ,
            (∑ i : Fin I.items.length, if p = w i then (I.items[i.1] : ℤ) else 0) =
              ∑ j : Fin I.numTriples,
                if p = ((j.1 + 1 : ℝ), (j.1 + 1 : ℝ)) then (I.bound : ℤ) else 0 := fun p ↦ by
          have h1 := R.setTypeIndex_maximizerFinset p
          have h2 := R'.setTypeIndex_maximizerFinset p
          rw [hmax_eq p] at h1
          exact h1.symm.trans h2
        have hw_mem : ∀ i : Fin I.items.length, ∃ j : Fin I.numTriples,
            w i = ((j.1 + 1 : ℝ), (j.1 + 1 : ℝ)) := fun i ↦ by
          have hpos_lhs : 0 < ∑ k : Fin I.items.length,
              if w i = w k then (I.items[k.1] : ℤ) else 0 := by
            have h1 : (I.items[i.1] : ℤ) ≤ ∑ k : Fin I.items.length,
                if w i = w k then (I.items[k.1] : ℤ) else 0 := by
              have hmem := Finset.single_le_sum
                (f := fun k : Fin I.items.length ↦
                  if w i = w k then (I.items[k.1] : ℤ) else 0)
                (fun k _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i)
              simpa using hmem
            have hi_pos : (0 : ℤ) < (I.items[i.1] : ℤ) :=
              Nat.cast_pos.mpr (hwf.2.1 _ (List.getElem_mem i.2)).1
            omega
          rw [htype_eq (w i)] at hpos_lhs
          by_contra hno
          push Not at hno
          have hzero : (∑ j : Fin I.numTriples,
              if w i = ((j.1 + 1 : ℝ), (j.1 + 1 : ℝ)) then (I.bound : ℤ) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq (hno j)
          omega
        choose g hg using hw_mem
        refine ⟨hwf, g, fun j ↦ ?_⟩
        have hfib_sum_int :
            (∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j),
              (I.items[i.1] : ℤ)) = (I.bound : ℤ) := by
          have ht := htype_eq ((j.1 + 1 : ℝ), (j.1 + 1 : ℝ))
          have hrhs : (∑ k : Fin I.numTriples,
              if ((j.1 + 1 : ℝ), (j.1 + 1 : ℝ)) = ((k.1 + 1 : ℝ), (k.1 + 1 : ℝ)) then
                (I.bound : ℤ) else 0) = (I.bound : ℤ) := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj
              refine ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext ?_) hkj
              have h1 : (j.1 : ℝ) + 1 = (k.1 : ℝ) + 1 := congrArg Prod.fst heq
              have h2 : (j.1 : ℝ) = (k.1 : ℝ) := by linarith
              exact (Nat.cast_injective h2).symm
            · intro h; exact absurd (Finset.mem_univ j) h
          have hlhs : (∑ i : Fin I.items.length,
              if ((j.1 + 1 : ℝ), (j.1 + 1 : ℝ)) = w i then (I.items[i.1] : ℤ) else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j),
                (I.items[i.1] : ℤ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hg i]
            by_cases hij : g i = j
            · simp [hij]
            · have hne : ((j.1 + 1 : ℝ), (j.1 + 1 : ℝ)) ≠
                  (((g i).1 + 1 : ℝ), ((g i).1 + 1 : ℝ)) := fun heq ↦ hij (Fin.ext (by
                have h1 : (j.1 : ℝ) + 1 = ((g i).1 : ℝ) + 1 := congrArg Prod.fst heq
                have h2 : (j.1 : ℝ) = ((g i).1 : ℝ) := by linarith
                exact (Nat.cast_injective h2).symm))
              simp [hij, hne]
          linarith
        have hfib_sum :
            (∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j),
              I.items[i.1]) = I.bound := by
          exact_mod_cast hfib_sum_int
        exact ⟨hwf.card_eq_three_of_sum_eq_bound hmpos hfib_sum, hfib_sum⟩
      · -- Backward: a 3-partition solution `g` yields weights `w i = (g i + 1, g i + 1)`
        rintro ⟨_, g, hg⟩
        have hJpos : ∀ a ∈ J.supplies, 0 < a := fun a ha ↦ (hwf.2.1 a ha).1
        let w : Fin J.supplies.length → ℝ × ℝ := fun i ↦ (((g i).1 + 1 : ℝ), ((g i).1 + 1 : ℝ))
        refine ⟨hJwf, hJpos, w, fun x hx ↦ ?_⟩
        have hx' : x ∈ triangleGrid ((I.numTriples * I.bound : ℕ) : ℤ) := hx
        rw [hJval x hx', threePartTargetRep_valuation I.numTriples I.bound hTpos hx']
        have hRtot : (J.mkRep hJpos w).totalSupply = I.numTriples * I.bound := by
          rw [J.mkRep_totalSupply hJpos w]; exact hwf.2.2
        rw [mem_triangleGrid_iff] at hx'
        let x₁ := x.1.toNat
        let x₂ := x.2.toNat
        let s := x₁ + x₂
        have hs : s ≤ I.numTriples * I.bound := by omega
        have hq : s / I.bound ≤ I.numTriples := Nat.div_le_of_le_mul (by rwa [mul_comm])
        refine (le_antisymm ?_ ?_).symm
        · let p : ℝ × ℝ := (((I.numTriples - s / I.bound : ℕ) : ℝ),
            ((I.numTriples - s / I.bound : ℕ) : ℝ))
          have hle := (J.mkRep hJpos w).tiltedVal_le_sum_agentMaxGain p
            (hRtot.symm ▸ (mem_triangleGrid_iff.mpr hx'))
          rw [tiltedVal_def, slopePair_def] at hle
          have hgains : (∑ i : Fin (J.mkRep hJpos w).numAgents,
              ((J.mkRep hJpos w).supply i : ℝ) *
                agentMaxGain ((J.mkRep hJpos w).weights i) p) =
              (I.bound : ℝ) * (((s / I.bound) * (s / I.bound + 1) / 2 : ℕ) : ℝ) := by
            rw [← greedyVal_sum_gains I.numTriples I.bound (s / I.bound) hq]
            change (∑ i : Fin I.items.length, (I.items[i.1] : ℝ) *
              agentMaxGain (((g i).1 + 1 : ℝ), ((g i).1 + 1 : ℝ)) p) = _
            rw [(Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ ↦ Finset.mem_univ _) _).symm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hsum_j : (∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j),
                (I.items[i.1] : ℝ)) = (I.bound : ℝ) := by exact_mod_cast (hg j).2
            calc (∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j),
                    (I.items[i.1] : ℝ) *
                      agentMaxGain (((g i).1 + 1 : ℝ), ((g i).1 + 1 : ℝ)) p)
                = ∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j),
                    (I.items[i.1] : ℝ) * agentMaxGain ((j.1 + 1 : ℝ), (j.1 + 1 : ℝ)) p :=
                  Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
              _ = (∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j),
                    (I.items[i.1] : ℝ)) * agentMaxGain ((j.1 + 1 : ℝ), (j.1 + 1 : ℝ)) p := by
                  rw [Finset.sum_mul]
              _ = (I.bound : ℝ) * agentMaxGain ((j.1 + 1 : ℝ), (j.1 + 1 : ℝ)) p := by rw [hsum_j]
          have hpx : ((I.numTriples - s / I.bound : ℕ) : ℝ) * (x.1 : ℝ) +
              ((I.numTriples - s / I.bound : ℕ) : ℝ) * (x.2 : ℝ) =
              ((I.numTriples - s / I.bound : ℕ) : ℝ) * (s : ℝ) := by
            have hc : (x.1 : ℝ) + (x.2 : ℝ) = (s : ℝ) := by
              have h1 : (x₁ : ℤ) = x.1 := Int.toNat_of_nonneg hx'.1
              have h2 : (x₂ : ℤ) = x.2 := Int.toNat_of_nonneg hx'.2.1
              exact_mod_cast (by omega : x.1 + x.2 = (s : ℤ))
            rw [← mul_add, hc]
          have hid := greedyVal_real_identity I.numTriples I.bound s hs
          dsimp only at hid
          linarith
        · -- Distribute each fiber's target usage `greedyCap k T s j ≤ T` across agents in `g⁻¹(j)`
          have hfib_alloc : ∀ j : Fin I.numTriples,
              ∃ d : Fin I.items.length → ℕ,
                (∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j), d i) =
                  greedyCap I.numTriples I.bound s j ∧
                ∀ i, d i ≤ I.items[i.1] := fun j ↦ by
            let S := Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j)
            let e : Fin S.card ≃ S := (S.equivFin).symm
            have hcap_le : greedyCap I.numTriples I.bound s j ≤ I.bound :=
              greedyCap_le I.numTriples I.bound s hTpos j
            have hSsum : (∑ t : Fin S.card, I.items[(e t).1.1]) =
                greedyCap I.numTriples I.bound s j +
                  (I.bound - greedyCap I.numTriples I.bound s j) := by
              have h1 : (∑ t : Fin S.card, I.items[(e t).1.1]) = ∑ i ∈ S, I.items[i.1] := by
                rw [← Finset.sum_coe_sort S]
                exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
              rw [h1, (hg j).2]; omega
            obtain ⟨u, hu1, _, huc⟩ := prefixSplit (fun t : Fin S.card ↦ I.items[(e t).1.1])
              (greedyCap I.numTriples I.bound s j)
              (I.bound - greedyCap I.numTriples I.bound s j) hSsum
            refine ⟨fun i ↦ if hi : i ∈ S then (u (e.symm ⟨i, hi⟩)).1 else 0, ?_, ?_⟩
            · have : (∑ i ∈ S, if hi : i ∈ S then (u (e.symm ⟨i, hi⟩)).1 else 0) =
                  ∑ t : Fin S.card, (u t).1 := by
                rw [← Finset.sum_coe_sort S]
                refine Fintype.sum_equiv e.symm _ _ fun ⟨i, hi⟩ ↦ by simp [hi]
              exact this.trans hu1
            · intro i; dsimp only; split_ifs with hi
              · have := huc (e.symm ⟨i, hi⟩); simp only [Equiv.apply_symm_apply] at this; omega
              · exact Nat.zero_le _
          choose df hdf_sum hdf_le using hfib_alloc
          let d : Fin I.items.length → ℕ := fun i ↦ df (g i) i
          have hd_sum : (∑ i : Fin I.items.length, d i) = x₁ + x₂ := by
            rw [(Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ ↦ Finset.mem_univ _) d).symm]
            have h1 : (∑ j : Fin I.numTriples,
                ∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j), d i) =
                ∑ j : Fin I.numTriples, greedyCap I.numTriples I.bound s j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j), d i) =
                  ∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j), df j i :=
                Finset.sum_congr rfl fun i hi ↦ by simp [d, (Finset.mem_filter.mp hi).2]
              rw [h2, hdf_sum j]
            rw [h1, greedyCap_sum I.numTriples I.bound s hs]
          obtain ⟨y, hy1, hy2, hyc⟩ := prefixSplit d x₁ x₂ hd_sum
          let y' : Fin (J.mkRep hJpos w).numAgents → ℕ × ℕ := y
          have hfeas : (J.mkRep hJpos w).IsFeasibleAlloc x y' := by
            rw [AssignmentRep.isFeasibleAlloc_def]
            refine ⟨?_, ?_, fun i ↦ (hyc i).le.trans (hdf_le (g i) i)⟩
            · rw [← Nat.cast_sum]
              change ((∑ i : Fin I.items.length, (y i).1 : ℕ) : ℤ) = x.1
              rw [hy1]; exact Int.toNat_of_nonneg hx'.1
            · rw [← Nat.cast_sum]
              change ((∑ i : Fin I.items.length, (y i).2 : ℕ) : ℤ) = x.2
              rw [hy2]; exact Int.toNat_of_nonneg hx'.2.1
          have hwt : (J.mkRep hJpos w).allocWeight y' =
              (greedyVal I.numTriples I.bound s : ℝ) := by
            rw [AssignmentRep.allocWeight_def, ← greedyCap_weighted_sum I.numTriples I.bound s hs]
            change (∑ i : Fin I.items.length,
              ((((g i).1 : ℝ) + 1) * ((y i).1 : ℝ) + (((g i).1 : ℝ) + 1) * ((y i).2 : ℝ))) = _
            rw [(Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ ↦ Finset.mem_univ _) _).symm]
            push_cast
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j),
                ((((g i).1 : ℝ) + 1) * ((y i).1 : ℝ) + (((g i).1 : ℝ) + 1) * ((y i).2 : ℝ))) =
                ((j.1 : ℝ) + 1) * ((∑ i ∈ Finset.univ.filter
                  (fun i : Fin I.items.length ↦ g i = j), d i : ℕ) : ℝ) := by
              push_cast
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hgi := (Finset.mem_filter.mp hi).2
              have hci : ((y i).1 : ℝ) + ((y i).2 : ℝ) = (d i : ℝ) := by exact_mod_cast hyc i
              rw [hgi, ← mul_add, hci]
            rw [h1]
            have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j), d i) =
                greedyCap I.numTriples I.bound s j := by
              have h3 : (∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j), d i) =
                  ∑ i ∈ Finset.univ.filter (fun i : Fin I.items.length ↦ g i = j), df j i :=
                Finset.sum_congr rfl fun i hi ↦ by simp [d, (Finset.mem_filter.mp hi).2]
              rw [h3, hdf_sum j]
            rw [h2]
          exact hwt ▸ (J.mkRep hJpos w).allocWeight_le_valuation hfeas
  · simp only [hwf, ↓reduceIte]
    exact ⟨fun h ↦ absurd h noWitnessDetermineWeight_not_mem, fun h ↦ absurd h.1 hwf⟩

/-! ### `Determine-Opt-Weight` Carrier and Reduction (Corollary 3.4) -/

/-- Decision version of `Determine-Opt-Weight`: a base instance `(g, G, φ)` together with an
integer distance threshold `threshold` ($K \in \mathbb{Z}_{\ge 0}$). -/
@[ext]
structure DetermineOptWeightInstance where
  /-- Underlying function table and supply instance. -/
  base : DetermineWeightInstance
  /-- Nonnegative integer upper bound on the approximation distance $\|f - g\|$. -/
  threshold : ℕ
  deriving DecidableEq, Repr

namespace DetermineOptWeightInstance

/-- Flattened natural-number list encoding `base.toNatList ++ [threshold]`. -/
def toNatList (I : DetermineOptWeightInstance) : List ℕ :=
  I.base.toNatList ++ [I.threshold]

lemma toNatList_def (I : DetermineOptWeightInstance) :
    I.toNatList = I.base.toNatList ++ [I.threshold] := by rfl

theorem toNatList_injective : Function.Injective toNatList := by
  rintro ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ h
  simp only [toNatList] at h
  have hlen : b₁.toNatList.length = b₂.toNatList.length := by
    have := congrArg List.length h; simp at this; omega
  have ⟨hb, ht⟩ := List.append_inj h hlen
  simp only [List.cons.injEq, and_true] at ht
  exact DetermineOptWeightInstance.ext (DetermineWeightInstance.toNatList_injective hb) ht

end DetermineOptWeightInstance

/-- Prefix-free unary encoding of `DetermineOptWeightInstance`. -/
def encodeUnaryDetermineOptWeight (I : DetermineOptWeightInstance) : List Bool :=
  Computability.encodeUnaryNatList I.toNatList

lemma encodeUnaryDetermineOptWeight_def (I : DetermineOptWeightInstance) :
    encodeUnaryDetermineOptWeight I = Computability.encodeUnaryNatList I.toNatList := by rfl

/-- Compact binary encoding of `DetermineOptWeightInstance`. -/
def encodeBinaryDetermineOptWeight (I : DetermineOptWeightInstance) : List Bool :=
  Computability.encodeBinaryNatList I.toNatList

lemma encodeBinaryDetermineOptWeight_def (I : DetermineOptWeightInstance) :
    encodeBinaryDetermineOptWeight I = Computability.encodeBinaryNatList I.toNatList := by rfl

theorem encodeUnaryDetermineOptWeight_injective :
    Function.Injective encodeUnaryDetermineOptWeight :=
  Computability.encodeUnaryNatList_injective.comp DetermineOptWeightInstance.toNatList_injective

theorem encodeBinaryDetermineOptWeight_injective :
    Function.Injective encodeBinaryDetermineOptWeight :=
  Computability.encodeBinaryNatList_injective.comp DetermineOptWeightInstance.toNatList_injective

/-- Polynomial-time unary-to-binary conversion for `DetermineOptWeightInstance`. -/
theorem computableInPolyTime_unaryToBinary_determineOptWeight :
    Computability.ComputableInPolyTime encodeUnaryDetermineOptWeight
      encodeBinaryDetermineOptWeight id := by
  rcases Computability.computableInPolyTime_iff.mp
      Computability.computableInPolyTime_unaryToBinaryNatList with ⟨M⟩
  exact Computability.computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ M.outputsFun I.toNatList }⟩

/-- Decision language for `Determine-Opt-Weight` under the $\ell_1$-norm. -/
def determineOptWeightL1Language : Set DetermineOptWeightInstance :=
  {I | I.base.IsWellFormed ∧
    ∃ (hpos : ∀ a ∈ I.base.supplies, 0 < a) (w : Fin I.base.supplies.length → ℝ × ℝ),
      l1Dist (I.base.totalSupply : ℤ) (I.base.mkRep hpos w).valuation I.base.valFn ≤
        (I.threshold : ℝ)}

@[simp] lemma mem_determineOptWeightL1Language_iff {I : DetermineOptWeightInstance} :
    I ∈ determineOptWeightL1Language ↔
      I.base.IsWellFormed ∧
        ∃ (hpos : ∀ a ∈ I.base.supplies, 0 < a) (w : Fin I.base.supplies.length → ℝ × ℝ),
          l1Dist (I.base.totalSupply : ℤ) (I.base.mkRep hpos w).valuation I.base.valFn ≤
            (I.threshold : ℝ) := by rfl

/-- Decision language for `Determine-Opt-Weight` under the $\ell_\infty$-norm. -/
def determineOptWeightLinfLanguage : Set DetermineOptWeightInstance :=
  {I | I.base.IsWellFormed ∧
    ∃ (hpos : ∀ a ∈ I.base.supplies, 0 < a) (w : Fin I.base.supplies.length → ℝ × ℝ),
      linfDist (I.base.totalSupply : ℤ) (I.base.mkRep hpos w).valuation I.base.valFn ≤
        (I.threshold : ℝ)}

@[simp] lemma mem_determineOptWeightLinfLanguage_iff {I : DetermineOptWeightInstance} :
    I ∈ determineOptWeightLinfLanguage ↔
      I.base.IsWellFormed ∧
        ∃ (hpos : ∀ a ∈ I.base.supplies, 0 < a) (w : Fin I.base.supplies.length → ℝ × ℝ),
          linfDist (I.base.totalSupply : ℤ) (I.base.mkRep hpos w).valuation I.base.valFn ≤
            (I.threshold : ℝ) := by rfl

/-- Zero-threshold reduction from `Determine-Weight` to `Determine-Opt-Weight`. -/
def determineWeightToOptWeight (I : DetermineWeightInstance) : DetermineOptWeightInstance :=
  ⟨I, 0⟩

lemma determineWeightToOptWeight_def (I : DetermineWeightInstance) :
    determineWeightToOptWeight I = ⟨I, 0⟩ := by rfl

/-- Exact reduction equivalence for `Determine-Opt-Weight` under the $\ell_1$-norm. -/
theorem determineWeightToOptWeight_mem_L1_iff (I : DetermineWeightInstance) :
    determineWeightToOptWeight I ∈ determineOptWeightL1Language ↔ I ∈ determineWeightLanguage := by
  simp only [mem_determineOptWeightL1Language_iff, determineWeightToOptWeight, Nat.cast_zero,
    mem_determineWeightLanguage_iff, DetermineWeightInstance.HasWeightRep]
  constructor
  · rintro ⟨hwf, hpos, w, hle⟩
    have h0 : l1Dist (I.totalSupply : ℤ) (I.mkRep hpos w).valuation I.valFn = 0 :=
      le_antisymm hle (l1Dist_nonneg _ _ _)
    rw [l1Dist_eq_zero_iff] at h0
    exact ⟨hwf, hpos, w, fun x hx ↦ (h0 x hx).symm⟩
  · rintro ⟨hwf, hpos, w, heq⟩
    refine ⟨hwf, hpos, w, ?_⟩
    have h0 : l1Dist (I.totalSupply : ℤ) (I.mkRep hpos w).valuation I.valFn = 0 :=
      (l1Dist_eq_zero_iff _ _ _).mpr fun x hx ↦ (heq x hx).symm
    rw [h0]

/-- Exact reduction equivalence for `Determine-Opt-Weight` under the $\ell_\infty$-norm. -/
theorem determineWeightToOptWeight_mem_Linf_iff (I : DetermineWeightInstance) :
    determineWeightToOptWeight I ∈ determineOptWeightLinfLanguage ↔
      I ∈ determineWeightLanguage := by
  simp only [mem_determineOptWeightLinfLanguage_iff, determineWeightToOptWeight, Nat.cast_zero,
    mem_determineWeightLanguage_iff, DetermineWeightInstance.HasWeightRep]
  constructor
  · rintro ⟨hwf, hpos, w, hle⟩
    have h0 : linfDist (I.totalSupply : ℤ) (I.mkRep hpos w).valuation I.valFn = 0 :=
      le_antisymm hle (linfDist_nonneg _ _ _)
    rw [linfDist_eq_zero_iff (Nat.cast_nonneg _)] at h0
    exact ⟨hwf, hpos, w, fun x hx ↦ (h0 x hx).symm⟩
  · rintro ⟨hwf, hpos, w, heq⟩
    refine ⟨hwf, hpos, w, ?_⟩
    have h0 : linfDist (I.totalSupply : ℤ) (I.mkRep hpos w).valuation I.valFn = 0 :=
      (linfDist_eq_zero_iff (Nat.cast_nonneg _) _ _).mpr fun x hx ↦ (heq x hx).symm
    rw [h0]

end Papers.arxiv_2406_06152
