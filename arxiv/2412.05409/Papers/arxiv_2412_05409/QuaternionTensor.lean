module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Flamant, Xavier Luciani, Sebastian
   Miron, Yassine Zniyed, "Multilinear Analysis of Quaternion Arrays: Theory and Computation",
   arXiv:2412.05409, https://arxiv.org/abs/2412.05409, DOI: https://doi.org/10.1137/24m1715532.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05409.HRMultilinear

/-!
# Quaternion Tensors: Mode Products, Unfoldings, and Tucker Format

Formalization of Sections 3.3–3.4 ("Transformations rules for quaternion tensors" and "Tucker
format of quaternion tensors") of J. Flamant, X. Luciani, S. Miron, and Y. Zniyed,
*"Multilinear Analysis of Quaternion Arrays: Theory and Computation"* (`arXiv:2412.05409`),
establishing rectangular $n$-mode products, mode unfoldings, commutativity and composition laws,
change-of-basis via successive mode products, and the third-order Tucker decomposition.

## Main declarations

* **Mode products and unfoldings for order $D = d + 2$**: `updateType`, `getMidIdx`,
  `updateMidIdx`, `setMidIdx`, `modeOneProd`, `modeMidProd`, `modeLastProd`, `unfoldFirst`,
  `unfoldMid`, `unfoldLast`, `eq_modeOneProd_iff_unfoldFirst`, `eq_modeMidProd_iff_unfoldMid`,
  `eq_modeLastProd_iff_unfoldLast`, `modeLastProd_modeOneProd`, `modeMidProd_modeOneProd`,
  `modeLastProd_modeMidProd`, `modeMidProd_comm`, `modeOneProd_modeOneProd`,
  `modeLastProd_modeLastProd`, `modeMidProd_modeMidProd`, `modeMidProdAll`,
  `toArray_changeOfBasis_eq_modeProd`.
* **Third-order tensors, slices, and Tucker format**: `QuatTensor3`, `quatTensor3EquivQuatArray`,
  `mode1Prod`, `mode2Prod`, `mode3Prod`, `tucker`, `tucker_apply`, `unfold1`, `unfold2`,
  `unfold3`, `unfold1_tucker`, `unfold3_tucker`, `ofRealTensor3`, `unfold2_tucker_ofReal`,
  `horizSlice`, `latSlice`, `frontSlice`, `exists_nonreal_tucker_witness`,
  `exists_unfold2_tucker_ne_of_nonreal_core`.

## Source correspondence

* `main.tex` (`\label{sec:quaternion_tensor_def}`):
  - `\label{sub:transformationRules}`, `\label{def:nModeProductQuaternionTensor}`,
    `\label{prop:commutativity}`, `\label{prop:combination}`, `\label{eq:changeofbasisNmode}`:
    `modeOneProd`, `modeMidProd`, `modeLastProd`, `unfoldFirst`, `unfoldMid`, `unfoldLast`,
    `eq_modeOneProd_iff_unfoldFirst`, `eq_modeMidProd_iff_unfoldMid`,
    `eq_modeLastProd_iff_unfoldLast`, `modeLastProd_modeOneProd`, `modeMidProd_modeOneProd`,
    `modeLastProd_modeMidProd`, `modeMidProd_comm`, `modeOneProd_modeOneProd`,
    `modeLastProd_modeLastProd`, `modeMidProd_modeMidProd`, `modeMidProdAll`,
    `toArray_changeOfBasis_eq_modeProd`.
  - `\label{sub:tucker_format}`, `\label{eq:QTucker}`, `\label{eq:tuckerFormat_elementwise}`,
    `\label{eq:unfoldingTucker_1}`, `\label{eq:unfoldingTucker_3}`,
    `\label{eq:unfoldingTucker_2_real}`: `QuatTensor3`, `quatTensor3EquivQuatArray`,
    `mode1Prod`, `mode2Prod`, `mode3Prod`, `tucker`, `tucker_apply`, `unfold1`, `unfold2`,
    `unfold3`, `unfold1_tucker`, `unfold3_tucker`, `ofRealTensor3`, `unfold2_tucker_ofReal`,
    `horizSlice`, `latSlice`, `frontSlice`, `exists_nonreal_tucker_witness`,
    `exists_unfold2_tucker_ne_of_nonreal_core`.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2412_05409

/-! ### 3. Mode products, unfoldings, commutativity, and composition for order $D = d + 2$ -/

section ModeProducts

universe u

private lemma quat_coe_comm (r : ℝ) (q : ℍ[ℝ]) : (r : ℍ[ℝ]) * q = q * (r : ℍ[ℝ]) := by
  ext <;> simp [mul_comm]

private lemma quat_coe_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ a ∈ s, f a : ℝ) : ℍ[ℝ]) = ∑ a ∈ s, (f a : ℍ[ℝ]) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Replace the `k`-th middle-mode index type in `ιm : Fin d → Type u` by `κ`. -/
abbrev updateType {d : ℕ} (ιm : Fin d → Type u) (k : Fin d) (κ : Type u) : Fin d → Type u :=
  Function.update ιm k κ

theorem updateType_def {d : ℕ} (ιm : Fin d → Type u) (k : Fin d) (κ : Type u) :
    updateType ιm k κ = Function.update ιm k κ := rfl

/-- `Fintype` instance on updated middle-mode index families. -/
instance instFintypeUpdateType {d : ℕ} (ιm : Fin d → Type u) (k : Fin d) (κ : Type u)
    [∀ j, Fintype (ιm j)] [Fintype κ] (j : Fin d) : Fintype (updateType ιm k κ j) := by
  dsimp only [updateType, Function.update]
  split_ifs with h
  · subst h; exact ‹Fintype κ›
  · exact ‹∀ j, Fintype (ιm j)› j

/-- Canonical equivalence `updateType ιm k κ k ≃ κ`. -/
def updateTypeSelfEquiv {d : ℕ} (ιm : Fin d → Type u) (k : Fin d) (κ : Type u) :
    updateType ιm k κ k ≃ κ :=
  Equiv.cast (Function.update_self k κ ιm)

/-- Extract the `k`-th coordinate in `κ` from `im : ∀ j : Fin d, updateType ιm k κ j`. -/
def getMidIdx {d : ℕ} {ιm : Fin d → Type u} (k : Fin d) {κ : Type u}
    (im : ∀ j : Fin d, updateType ιm k κ j) : κ :=
  updateTypeSelfEquiv ιm k κ (im k)

/-- Replace the `k`-th coordinate of `im : ∀ j : Fin d, updateType ιm k κ j` by `ik : ιm k`
to form a tuple in `∀ j : Fin d, ιm j`. -/
def updateMidIdx {d : ℕ} {ιm : Fin d → Type u} (k : Fin d) {κ : Type u}
    (im : ∀ j : Fin d, updateType ιm k κ j) (ik : ιm k) (j : Fin d) : ιm j :=
  if h : j = k then h ▸ ik else cast (Function.update_of_ne h κ ιm) (im j)

/-- Replace the `k`-th coordinate of `jm : ∀ j : Fin d, ιm j` by `jk : κ` to form a tuple in
`∀ j : Fin d, updateType ιm k κ j`. -/
def setMidIdx {d : ℕ} {ιm : Fin d → Type u} (k : Fin d) {κ : Type u}
    (jm : ∀ j : Fin d, ιm j) (jk : κ) (j : Fin d) : updateType ιm k κ j :=
  if h : j = k then h ▸ (updateTypeSelfEquiv ιm k κ).symm jk
  else cast (Function.update_of_ne h κ ιm).symm (jm j)

@[simp] theorem getMidIdx_setMidIdx {d : ℕ} {ιm : Fin d → Type u} (k : Fin d) {κ : Type u}
    (jm : ∀ j, ιm j) (jk : κ) :
    getMidIdx k (setMidIdx k jm jk) = jk := by
  simp [getMidIdx, setMidIdx]

@[simp] theorem updateMidIdx_setMidIdx {d : ℕ} {ιm : Fin d → Type u} (k : Fin d) {κ : Type u}
    (jm : ∀ j, ιm j) (jk : κ) (ik : ιm k) :
    updateMidIdx k (setMidIdx k jm jk) ik = Function.update jm k ik := by
  funext j
  by_cases h : j = k
  · subst h; simp [updateMidIdx]
  · simp [updateMidIdx, setMidIdx, h]

@[simp] theorem setMidIdx_updateMidIdx_getMidIdx {d : ℕ} {ιm : Fin d → Type u} (k : Fin d)
    {κ : Type u} (im : ∀ j, updateType ιm k κ j) (ik : ιm k) :
    setMidIdx k (updateMidIdx k im ik) (getMidIdx k im) = im := by
  funext j
  by_cases h : j = k
  · subst h; simp [setMidIdx, getMidIdx]
  · simp [setMidIdx, updateMidIdx, h]

@[simp] theorem updateMidIdx_apply_self {d : ℕ} {ιm : Fin d → Type u} (k : Fin d) {κ : Type u}
    (im : ∀ j, updateType ιm k κ j) (ik : ιm k) :
    updateMidIdx k im ik k = ik := by
  simp [updateMidIdx]

/-- First-mode (direct quaternion) product `T ×₁^D U` of `T : QuatArray ι₁ ιm ιD` with
`U : Matrix κ₁ ι₁ ℍ[ℝ]`. -/
def modeOneProd {ι₁ κ₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD : Type*} [Fintype ι₁]
    (T : QuatArray ι₁ ιm ιD) (U : Matrix κ₁ ι₁ ℍ[ℝ]) : QuatArray κ₁ ιm ιD :=
  fun j₁ im iD ↦ ∑ i₁ : ι₁, U j₁ i₁ * T i₁ im iD

theorem modeOneProd_def {ι₁ κ₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD : Type*} [Fintype ι₁]
    (T : QuatArray ι₁ ιm ιD) (U : Matrix κ₁ ι₁ ℍ[ℝ]) :
    modeOneProd T U = fun j₁ im iD ↦ ∑ i₁ : ι₁, U j₁ i₁ * T i₁ im iD := rfl

@[simp] theorem modeOneProd_apply {ι₁ κ₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD : Type*}
    [Fintype ι₁] (T : QuatArray ι₁ ιm ιD) (U : Matrix κ₁ ι₁ ℍ[ℝ])
    (j₁ : κ₁) (im : ∀ k, ιm k) (iD : ιD) :
    modeOneProd T U j₁ im iD = ∑ i₁ : ι₁, U j₁ i₁ * T i₁ im iD := rfl

/-- Middle `k`-mode (real) product `T ×_k U` of `T : QuatArray ι₁ ιm ιD` with a real matrix
`U : Matrix κ (ιm k) ℝ`. -/
def modeMidProd {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type u} {ιD : Type*}
    (T : QuatArray ι₁ ιm ιD) (k : Fin d) {κ : Type u} [Fintype (ιm k)]
    (U : Matrix κ (ιm k) ℝ) : QuatArray ι₁ (updateType ιm k κ) ιD :=
  fun i₁ im iD ↦ ∑ ik : ιm k, T i₁ (updateMidIdx k im ik) iD * (U (getMidIdx k im) ik : ℍ[ℝ])

theorem modeMidProd_def {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type u} {ιD : Type*}
    (T : QuatArray ι₁ ιm ιD) (k : Fin d) {κ : Type u} [Fintype (ιm k)]
    (U : Matrix κ (ιm k) ℝ) :
    modeMidProd T k U = fun i₁ im iD ↦
      ∑ ik : ιm k, T i₁ (updateMidIdx k im ik) iD * (U (getMidIdx k im) ik : ℍ[ℝ]) := rfl

@[simp] theorem modeMidProd_apply {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type u} {ιD : Type*}
    (T : QuatArray ι₁ ιm ιD) (k : Fin d) {κ : Type u} [Fintype (ιm k)]
    (U : Matrix κ (ιm k) ℝ) (i₁ : ι₁) (im : ∀ j, updateType ιm k κ j) (iD : ιD) :
    modeMidProd T k U i₁ im iD =
      ∑ ik : ιm k, T i₁ (updateMidIdx k im ik) iD * (U (getMidIdx k im) ik : ℍ[ℝ]) := rfl

/-- Because `U` is real-valued, `modeMidProd` equivalently multiplies on the left by `U`. -/
theorem modeMidProd_eq_sum_left {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type u} {ιD : Type*}
    (T : QuatArray ι₁ ιm ιD) (k : Fin d) {κ : Type u} [Fintype (ιm k)]
    (U : Matrix κ (ιm k) ℝ) (i₁ : ι₁) (im : ∀ j, updateType ιm k κ j) (iD : ιD) :
    modeMidProd T k U i₁ im iD =
      ∑ ik : ιm k, (U (getMidIdx k im) ik : ℍ[ℝ]) * T i₁ (updateMidIdx k im ik) iD :=
  Finset.sum_congr rfl fun ik _ ↦ (Algebra.commutes (U (getMidIdx k im) ik) _).symm

/-- Last-mode (reverse quaternion) product `T ×_D^R U` of `T : QuatArray ι₁ ιm ιD` with
`U : Matrix κD ιD ℍ[ℝ]`. -/
def modeLastProd {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD κD : Type*} [Fintype ιD]
    (T : QuatArray ι₁ ιm ιD) (U : Matrix κD ιD ℍ[ℝ]) : QuatArray ι₁ ιm κD :=
  fun i₁ im jD ↦ ∑ iD : ιD, T i₁ im iD * U jD iD

theorem modeLastProd_def {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD κD : Type*} [Fintype ιD]
    (T : QuatArray ι₁ ιm ιD) (U : Matrix κD ιD ℍ[ℝ]) :
    modeLastProd T U = fun i₁ im jD ↦ ∑ iD : ιD, T i₁ im iD * U jD iD := rfl

@[simp] theorem modeLastProd_apply {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD κD : Type*}
    [Fintype ιD] (T : QuatArray ι₁ ιm ιD) (U : Matrix κD ιD ℍ[ℝ])
    (i₁ : ι₁) (im : ∀ k, ιm k) (jD : κD) :
    modeLastProd T U i₁ im jD = ∑ iD : ιD, T i₁ im iD * U jD iD := rfl

/-- First-mode matrix unfolding `T_{(1)}` of an order-$(d+2)$ quaternion array `T`. -/
def unfoldFirst {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD : Type*}
    (T : QuatArray ι₁ ιm ιD) : Matrix ι₁ (ιD × (∀ k : Fin d, ιm k)) ℍ[ℝ] :=
  Matrix.of fun i₁ c ↦ T i₁ c.2 c.1

theorem unfoldFirst_def {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD : Type*}
    (T : QuatArray ι₁ ιm ιD) :
    unfoldFirst T = Matrix.of fun i₁ c ↦ T i₁ c.2 c.1 := rfl

@[simp] theorem unfoldFirst_apply {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD : Type*}
    (T : QuatArray ι₁ ιm ιD) (i₁ : ι₁) (c : ιD × (∀ k : Fin d, ιm k)) :
    unfoldFirst T i₁ c = T i₁ c.2 c.1 := rfl

@[simp] theorem unfoldFirst_inj {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD : Type*}
    {T₁ T₂ : QuatArray ι₁ ιm ιD} :
    unfoldFirst T₁ = unfoldFirst T₂ ↔ T₁ = T₂ :=
  ⟨fun h ↦ funext fun i₁ ↦ funext fun im ↦ funext fun iD ↦ congr_fun₂ h i₁ (iD, im),
    fun h ↦ h ▸ rfl⟩

/-- Complementary middle-mode index family omitting mode `k : Fin d`. -/
abbrev MidCompl {d : ℕ} (ιm : Fin d → Type u) (k : Fin d) : Type u :=
  ∀ j : {j : Fin d // j ≠ k}, ιm j.1

/-- Combine `ik : ιm k` and `cm : MidCompl ιm k` into a full middle-mode tuple. -/
def mergeMidIdx {d : ℕ} {ιm : Fin d → Type u} (k : Fin d)
    (ik : ιm k) (cm : MidCompl ιm k) (j : Fin d) : ιm j :=
  if h : j = k then h ▸ ik else cm ⟨j, h⟩

/-- Equivalence `MidCompl (updateType ιm k κ) k ≃ MidCompl ιm k`. -/
def midComplUpdateEquiv {d : ℕ} (ιm : Fin d → Type u) (k : Fin d) (κ : Type u) :
    MidCompl (updateType ιm k κ) k ≃ MidCompl ιm k where
  toFun cm j := cast (Function.update_of_ne j.2 κ ιm) (cm j)
  invFun cm j := cast (Function.update_of_ne j.2 κ ιm).symm (cm j)
  left_inv cm := funext fun j ↦ by simp
  right_inv cm := funext fun j ↦ by simp

/-- Column index equivalence for `unfoldMid k` after updating mode `k` to `κ`. -/
def unfoldMidColEquiv (ι₁ : Type*) {d : ℕ} (ιm : Fin d → Type u) (ιD : Type*)
    (k : Fin d) (κ : Type u) :
    (ιD × MidCompl (updateType ιm k κ) k × ι₁) ≃ (ιD × MidCompl ιm k × ι₁) :=
  Equiv.prodCongr (Equiv.refl ιD)
    (Equiv.prodCongr (midComplUpdateEquiv ιm k κ) (Equiv.refl ι₁))

/-- Middle `k`-mode matrix unfolding `T_{(k+2)}` of an order-$(d+2)$ quaternion array `T`. -/
def unfoldMid {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type u} {ιD : Type*}
    (k : Fin d) (T : QuatArray ι₁ ιm ιD) :
    Matrix (ιm k) (ιD × MidCompl ιm k × ι₁) ℍ[ℝ] :=
  Matrix.of fun ik c ↦ T c.2.2 (mergeMidIdx k ik c.2.1) c.1

theorem unfoldMid_def {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type u} {ιD : Type*}
    (k : Fin d) (T : QuatArray ι₁ ιm ιD) :
    unfoldMid k T = Matrix.of fun ik c ↦ T c.2.2 (mergeMidIdx k ik c.2.1) c.1 := rfl

@[simp] theorem unfoldMid_apply {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type u} {ιD : Type*}
    (k : Fin d) (T : QuatArray ι₁ ιm ιD) (ik : ιm k) (c : ιD × MidCompl ιm k × ι₁) :
    unfoldMid k T ik c = T c.2.2 (mergeMidIdx k ik c.2.1) c.1 := rfl

@[simp] theorem unfoldMid_inj {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type u} {ιD : Type*}
    (k : Fin d) {T₁ T₂ : QuatArray ι₁ ιm ιD} :
    unfoldMid k T₁ = unfoldMid k T₂ ↔ T₁ = T₂ := by
  refine ⟨fun h ↦ funext fun i₁ ↦ funext fun im ↦ funext fun iD ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hm : mergeMidIdx k (im k) (fun j ↦ im j.1) = im := by
    funext j; by_cases hj : j = k
    · subst hj; simp [mergeMidIdx]
    · simp [mergeMidIdx, hj]
  simpa [hm] using congr_fun₂ h (im k) (iD, (fun j ↦ im j.1), i₁)

/-- Last-mode matrix unfolding `T_{(D)}` of an order-$(d+2)$ quaternion array `T`. -/
def unfoldLast {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD : Type*}
    (T : QuatArray ι₁ ιm ιD) : Matrix ιD ((∀ k : Fin d, ιm k) × ι₁) ℍ[ℝ] :=
  Matrix.of fun iD c ↦ T c.2 c.1 iD

theorem unfoldLast_def {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD : Type*}
    (T : QuatArray ι₁ ιm ιD) :
    unfoldLast T = Matrix.of fun iD c ↦ T c.2 c.1 iD := rfl

@[simp] theorem unfoldLast_apply {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD : Type*}
    (T : QuatArray ι₁ ιm ιD) (iD : ιD) (c : (∀ k : Fin d, ιm k) × ι₁) :
    unfoldLast T iD c = T c.2 c.1 iD := rfl

@[simp] theorem unfoldLast_inj {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD : Type*}
    {T₁ T₂ : QuatArray ι₁ ιm ιD} :
    unfoldLast T₁ = unfoldLast T₂ ↔ T₁ = T₂ :=
  ⟨fun h ↦ funext fun i₁ ↦ funext fun im ↦ funext fun iD ↦ congr_fun₂ h iD (im, i₁),
    fun h ↦ h ▸ rfl⟩

/-- Unfolding characterization of the 1-mode product:
`T' = modeOneProd T U ↔ unfoldFirst T' = directMul U (unfoldFirst T)`. -/
theorem eq_modeOneProd_iff_unfoldFirst {ι₁ κ₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD : Type*}
    [Fintype ι₁] (T : QuatArray ι₁ ιm ιD) (U : Matrix κ₁ ι₁ ℍ[ℝ]) (T' : QuatArray κ₁ ιm ιD) :
    T' = modeOneProd T U ↔ unfoldFirst T' = directMul U (unfoldFirst T) := by
  rw [← unfoldFirst_inj]
  refine ⟨fun h ↦ h.trans ?_, fun h ↦ h.trans ?_⟩ <;> ext j₁ c <;> simp

/-- Unfolding characterization of the middle `k`-mode product:
`T' = modeMidProd T k U` holds iff `unfoldMid k T'` (reindexed along `updateTypeSelfEquiv`)
equals `(U.map Quaternion.coe) * unfoldMid k T`. -/
theorem eq_modeMidProd_iff_unfoldMid {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type u} {ιD : Type*}
    (T : QuatArray ι₁ ιm ιD) (k : Fin d) [Fintype (ιm k)] {κ : Type u}
    (U : Matrix κ (ιm k) ℝ) (T' : QuatArray ι₁ (updateType ιm k κ) ιD) :
    T' = modeMidProd T k U ↔
      (unfoldMid k T').reindex (updateTypeSelfEquiv ιm k κ)
        (unfoldMidColEquiv ι₁ ιm ιD k κ) =
        (U.map Quaternion.coe) * unfoldMid k T := by
  have hrhs :
      ((unfoldMid k (modeMidProd T k U)).reindex (updateTypeSelfEquiv ιm k κ)
        (unfoldMidColEquiv ι₁ ιm ιD k κ)) =
        (U.map Quaternion.coe) * unfoldMid k T := by
    refine Matrix.ext fun jk c ↦ ?_
    rcases c with ⟨iD, cm, i₁⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, unfoldMid_apply,
      unfoldMidColEquiv, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply, modeMidProd_eq_sum_left, Matrix.mul_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun ik _ ↦ ?_
    have hget : getMidIdx k (mergeMidIdx k ((updateTypeSelfEquiv ιm k κ).symm jk)
        ((midComplUpdateEquiv ιm k κ).symm cm)) = jk := by
      simp [getMidIdx, mergeMidIdx]
    have hupd : updateMidIdx k (mergeMidIdx k ((updateTypeSelfEquiv ιm k κ).symm jk)
        ((midComplUpdateEquiv ιm k κ).symm cm)) ik = mergeMidIdx k ik cm := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [updateMidIdx, mergeMidIdx]
      · simp [updateMidIdx, mergeMidIdx, midComplUpdateEquiv, hj]
    rw [hget, hupd]
  rw [← hrhs, (Matrix.reindex (updateTypeSelfEquiv ιm k κ)
    (unfoldMidColEquiv ι₁ ιm ιD k κ)).injective.eq_iff, unfoldMid_inj]

/-- Unfolding characterization of the last-mode product:
`T' = modeLastProd T U ↔ unfoldLast T' = reverseMul U (unfoldLast T)`. -/
theorem eq_modeLastProd_iff_unfoldLast {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD κD : Type*}
    [Fintype ιD] (T : QuatArray ι₁ ιm ιD) (U : Matrix κD ιD ℍ[ℝ]) (T' : QuatArray ι₁ ιm κD) :
    T' = modeLastProd T U ↔ unfoldLast T' = reverseMul U (unfoldLast T) := by
  rw [← unfoldLast_inj]
  refine ⟨fun h ↦ h.trans ?_, fun h ↦ h.trans ?_⟩ <;> ext jD c <;> simp

/-- Commutativity between the first-mode and last-mode products. -/
theorem modeLastProd_modeOneProd {ι₁ κ₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD κD : Type*}
    [Fintype ι₁] [Fintype ιD]
    (T : QuatArray ι₁ ιm ιD) (U₁ : Matrix κ₁ ι₁ ℍ[ℝ]) (UD : Matrix κD ιD ℍ[ℝ]) :
    modeLastProd (modeOneProd T U₁) UD = modeOneProd (modeLastProd T UD) U₁ := by
  funext j₁ im jD
  simp only [modeLastProd_apply, modeOneProd_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Commutativity between the first-mode product and any middle `k`-mode product. -/
theorem modeMidProd_modeOneProd {ι₁ κ₁ : Type*} {d : ℕ} {ιm : Fin d → Type u} {ιD : Type*}
    (T : QuatArray ι₁ ιm ιD) (U₁ : Matrix κ₁ ι₁ ℍ[ℝ]) (k : Fin d) {κ : Type u}
    [Fintype ι₁] [Fintype (ιm k)] (Uk : Matrix κ (ιm k) ℝ) :
    modeMidProd (modeOneProd T U₁) k Uk = modeOneProd (modeMidProd T k Uk) U₁ := by
  funext j₁ im iD
  simp only [modeMidProd_apply, modeOneProd_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Commutativity between any middle `k`-mode product and the last-mode product. -/
theorem modeLastProd_modeMidProd {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type u} {ιD κD : Type*}
    (T : QuatArray ι₁ ιm ιD) (k : Fin d) {κ : Type u} [Fintype (ιm k)] [Fintype ιD]
    (Uk : Matrix κ (ιm k) ℝ) (UD : Matrix κD ιD ℍ[ℝ]) :
    modeLastProd (modeMidProd T k Uk) UD = modeMidProd (modeLastProd T UD) k Uk := by
  funext i₁ im jD
  simp only [modeLastProd_apply, modeMidProd_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ik _ ↦ Finset.sum_congr rfl fun iD _ ↦ ?_
  rw [mul_assoc, mul_assoc, quat_coe_comm]

/-- Transport a real matrix along `updateType ιm k κ k' = ιm k'` for distinct modes `k ≠ k'`. -/
def liftMidMatrix {d : ℕ} {ιm : Fin d → Type u} {k k' : Fin d} (h : k ≠ k')
    (κ : Type u) {κ' : Type*} (U : Matrix κ' (ιm k') ℝ) :
    Matrix κ' (updateType ιm k κ k') ℝ :=
  U.submatrix id (Equiv.cast (Function.update_of_ne h.symm κ ιm))

/-- Commutation equivalence swapping two updates of `ιm` at distinct modes `k ≠ k'`. -/
def updateSwapEquiv {d : ℕ} (ιm : Fin d → Type u) {k k' : Fin d} (h : k ≠ k')
    (κ κ' : Type u) :
    (∀ j, updateType (updateType ιm k κ) k' κ' j) ≃
      (∀ j, updateType (updateType ιm k' κ') k κ j) :=
  Equiv.piCongrRight fun j ↦
    Equiv.cast (congrFun (Function.update_comm h κ κ' ιm) j)

/-- Commutativity between middle-mode products along distinct middle modes `k ≠ k'`. -/
theorem modeMidProd_comm {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type u} {ιD : Type*}
    [∀ j, Fintype (ιm j)] {k k' : Fin d} (h : k ≠ k') {κ κ' : Type u}
    [Fintype κ] [Fintype κ']
    (T : QuatArray ι₁ ιm ιD) (Uk : Matrix κ (ιm k) ℝ) (Uk' : Matrix κ' (ιm k') ℝ)
    (i₁ : ι₁) (im : ∀ j, updateType (updateType ιm k κ) k' κ' j) (iD : ιD) :
    modeMidProd (modeMidProd T k Uk) k' (liftMidMatrix h κ Uk') i₁ im iD =
      modeMidProd (modeMidProd T k' Uk') k (liftMidMatrix h.symm κ' Uk)
        i₁ (updateSwapEquiv ιm h κ κ' im) iD := by
  simp only [modeMidProd_apply]
  let ek' : updateType ιm k κ k' ≃ ιm k' := Equiv.cast (Function.update_of_ne h.symm κ ιm)
  let ek : updateType ιm k' κ' k ≃ ιm k := Equiv.cast (Function.update_of_ne h κ' ιm)
  rw [← ek'.symm.sum_comp, ← ek.symm.sum_comp]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ik _ ↦ Finset.sum_congr rfl fun ik' _ ↦ ?_
  have htuple :
      updateMidIdx k (updateMidIdx k' im (ek'.symm ik')) ik =
        updateMidIdx k' (updateMidIdx k (updateSwapEquiv ιm h κ κ' im) (ek.symm ik)) ik' := by
    funext j
    by_cases hjk : j = k
    · subst hjk
      simp [updateMidIdx, h, ek, Equiv.cast]
    · by_cases hjk' : j = k'
      · subst hjk'
        simp [updateMidIdx, h.symm, ek', Equiv.cast]
      · simp [updateMidIdx, updateSwapEquiv, hjk, hjk']
  have hgk' :
      liftMidMatrix h κ Uk' (getMidIdx k' im) (ek'.symm ik') =
        Uk' (getMidIdx k' (updateMidIdx k (updateSwapEquiv ιm h κ κ' im) (ek.symm ik))) ik' := by
    simp [liftMidMatrix, ek', getMidIdx, updateTypeSelfEquiv, updateMidIdx, updateSwapEquiv,
      h.symm]
  have hgk :
      Uk (getMidIdx k (updateMidIdx k' im (ek'.symm ik'))) ik =
        liftMidMatrix h.symm κ' Uk (getMidIdx k (updateSwapEquiv ιm h κ κ' im)) (ek.symm ik) := by
    simp [liftMidMatrix, ek, getMidIdx, updateTypeSelfEquiv, updateMidIdx, updateSwapEquiv, h]
  rw [htuple, hgk', hgk, mul_assoc, mul_assoc, ← Quaternion.coe_mul, ← Quaternion.coe_mul,
    mul_comm]

/-- Composition of successive 1-mode products uses the direct quaternion matrix product `V * U`. -/
theorem modeOneProd_modeOneProd {ι₁ κ₁ μ₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD : Type*}
    [Fintype ι₁] [Fintype κ₁]
    (T : QuatArray ι₁ ιm ιD) (U : Matrix κ₁ ι₁ ℍ[ℝ]) (V : Matrix μ₁ κ₁ ℍ[ℝ]) :
    modeOneProd (modeOneProd T U) V = modeOneProd T (V * U) := by
  funext l₁ im iD
  simp only [modeOneProd_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- `directMul` form of 1-mode product composition. -/
theorem modeOneProd_modeOneProd_directMul {ι₁ κ₁ μ₁ : Type*} {d : ℕ} {ιm : Fin d → Type*}
    {ιD : Type*} [Fintype ι₁] [Fintype κ₁]
    (T : QuatArray ι₁ ιm ιD) (U : Matrix κ₁ ι₁ ℍ[ℝ]) (V : Matrix μ₁ κ₁ ℍ[ℝ]) :
    modeOneProd (modeOneProd T U) V = modeOneProd T (directMul V U) := by
  rw [directMul_def, modeOneProd_modeOneProd]

/-- Composition of successive last-mode products uses the reverse quaternion matrix product
`reverseMul V U`. -/
theorem modeLastProd_modeLastProd {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type*} {ιD κD μD : Type*}
    [Fintype ιD] [Fintype κD]
    (T : QuatArray ι₁ ιm ιD) (U : Matrix κD ιD ℍ[ℝ]) (V : Matrix μD κD ℍ[ℝ]) :
    modeLastProd (modeLastProd T U) V = modeLastProd T (reverseMul V U) := by
  funext i₁ im lD
  simp only [modeLastProd_apply, reverseMul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Transport a second middle-mode factor `V : Matrix μ κ ℝ` along `updateTypeSelfEquiv`. -/
def liftMidMatrixSelf {d : ℕ} (ιm : Fin d → Type u) (k : Fin d) {κ μ : Type u}
    (V : Matrix μ κ ℝ) : Matrix μ (updateType ιm k κ k) ℝ :=
  V.submatrix id (updateTypeSelfEquiv ιm k κ)

/-- Idempotence equivalence `updateType (updateType ιm k κ) k μ ≃ updateType ιm k μ` on tuples. -/
def updateIdemEquiv {d : ℕ} (ιm : Fin d → Type u) (k : Fin d) (κ μ : Type u) :
    (∀ j, updateType (updateType ιm k κ) k μ j) ≃ (∀ j, updateType ιm k μ j) :=
  Equiv.piCongrRight fun j ↦ Equiv.cast (congrFun (Function.update_idem (a := k) κ μ ιm) j)

/-- Composition of successive middle `k`-mode products uses standard real matrix multiplication
`V * U`. -/
theorem modeMidProd_modeMidProd {ι₁ : Type*} {d : ℕ} {ιm : Fin d → Type u} {ιD : Type*}
    [∀ j, Fintype (ιm j)] (T : QuatArray ι₁ ιm ιD) (k : Fin d) {κ μ : Type u} [Fintype κ]
    (U : Matrix κ (ιm k) ℝ) (V : Matrix μ κ ℝ)
    (i₁ : ι₁) (im : ∀ j, updateType (updateType ιm k κ) k μ j) (iD : ιD) :
    modeMidProd (modeMidProd T k U) k (liftMidMatrixSelf ιm k V) i₁ im iD =
      modeMidProd T k (V * U) i₁ (updateIdemEquiv ιm k κ μ im) iD := by
  simp only [modeMidProd_apply, Matrix.mul_apply]
  rw [← (updateTypeSelfEquiv ιm k κ).symm.sum_comp]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ik _ ↦ ?_
  have hupd : ∀ jk : κ,
      updateMidIdx k (updateMidIdx k im ((updateTypeSelfEquiv ιm k κ).symm jk)) ik =
        updateMidIdx k (updateIdemEquiv ιm k κ μ im) ik := by
    intro jk; funext j
    by_cases hj : j = k
    · subst hj; simp [updateMidIdx]
    · simp [updateMidIdx, updateIdemEquiv, hj]
  have hget : getMidIdx k (updateIdemEquiv ιm k κ μ im) = getMidIdx k im := by
    simp [getMidIdx, updateTypeSelfEquiv, updateIdemEquiv]
  rw [hget, quat_coe_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun jk _ ↦ ?_
  have hget_inner :
      getMidIdx k (updateMidIdx k im ((updateTypeSelfEquiv ιm k κ).symm jk)) = jk := by
    simp [getMidIdx, updateMidIdx]
  have hV :
      liftMidMatrixSelf ιm k V (getMidIdx k im) ((updateTypeSelfEquiv ιm k κ).symm jk) =
        V (getMidIdx k im) jk := by
    simp [liftMidMatrixSelf]
  rw [hupd jk, hget_inner, hV, mul_assoc, ← Quaternion.coe_mul, mul_comm (U jk ik)]

/-- Prepend a coordinate `km₀ : κ₀` in mode `0` to a tail middle-mode tuple `im_tail`. -/
def consUpdate0 {d : ℕ} {ιm : Fin (d + 1) → Type u} {κ₀ : Type u}
    (km₀ : κ₀) (im_tail : ∀ k : Fin d, ιm k.succ) :
    ∀ j : Fin (d + 1), updateType ιm 0 κ₀ j :=
  Fin.cases ((updateTypeSelfEquiv ιm 0 κ₀).symm km₀)
    (fun k ↦ cast (Function.update_of_ne (Fin.succ_ne_zero k) κ₀ ιm).symm (im_tail k))

@[simp] private lemma getMidIdx_consUpdate0 {d : ℕ} {ιm : Fin (d + 1) → Type u} {κ₀ : Type u}
    (km₀ : κ₀) (im_tail : ∀ k : Fin d, ιm k.succ) :
    getMidIdx 0 (consUpdate0 km₀ im_tail) = km₀ := by
  simp [consUpdate0, getMidIdx]

@[simp] private lemma updateMidIdx_consUpdate0 {d : ℕ} {ιm : Fin (d + 1) → Type u} {κ₀ : Type u}
    (km₀ : κ₀) (im_tail : ∀ k : Fin d, ιm k.succ) (i₀ : ιm 0) :
    updateMidIdx 0 (consUpdate0 km₀ im_tail) i₀ = Fin.cons i₀ im_tail := by
  funext j
  refine Fin.cases ?_ ?_ j
  · simp [updateMidIdx]
  · intro k
    simp [updateMidIdx, Fin.succ_ne_zero k, consUpdate0]

/-- Successive application of `modeMidProd` across all $d$ middle modes of a quaternion array. -/
def modeMidProdAll {ι₁ : Type*} {d : ℕ} {ιm κm : Fin d → Type u} {ιD : Type*}
    [hfin : ∀ k, Fintype (ιm k)] (T : QuatArray ι₁ ιm ιD)
    (Am : ∀ k : Fin d, Matrix (κm k) (ιm k) ℝ) : QuatArray ι₁ κm ιD :=
  match d, ιm, κm, hfin, T, Am with
  | 0, _, _, _, T, _ => fun i₁ _ iD ↦ T i₁ (fun k ↦ k.elim0) iD
  | d + 1, ιm, κm, hfin, T, Am =>
    let _ : Fintype (ιm 0) := hfin 0
    let _ : ∀ k : Fin d, Fintype (ιm k.succ) := fun k ↦ hfin k.succ
    fun i₁ km iD ↦
      modeMidProdAll (d := d) (ιm := fun k ↦ ιm k.succ) (κm := fun k ↦ κm k.succ)
        (fun i₁' im_tail iD' ↦ modeMidProd T 0 (Am 0) i₁' (consUpdate0 (km 0) im_tail) iD')
        (fun k ↦ Am k.succ) i₁ (fun k ↦ km k.succ) iD

/-- Explicit entrywise formula for `modeMidProdAll`. -/
@[simp] theorem modeMidProdAll_apply {ι₁ : Type*} {d : ℕ} {ιm κm : Fin d → Type u} {ιD : Type*}
    [hfin : ∀ k, Fintype (ιm k)] (T : QuatArray ι₁ ιm ιD)
    (Am : ∀ k : Fin d, Matrix (κm k) (ιm k) ℝ)
    (i₁ : ι₁) (km : ∀ k, κm k) (iD : ιD) :
    modeMidProdAll T Am i₁ km iD =
      ∑ jm : (∀ k, ιm k),
        ((∏ k : Fin d, Am k (km k) (jm k) : ℝ) : ℍ[ℝ]) * T i₁ jm iD := by
  induction d with
  | zero =>
    let _ : Unique (∀ k : Fin 0, ιm k) :=
      { default := fun k ↦ k.elim0
        uniq := fun f ↦ funext fun k ↦ k.elim0 }
    rw [Fintype.sum_unique]
    simp [modeMidProdAll, Unique.default_eq (fun k : Fin 0 ↦ k.elim0)]
  | succ d ih =>
    simp only [modeMidProdAll]
    rw [@ih (fun k ↦ ιm k.succ) (fun k ↦ κm k.succ) (fun k ↦ hfin k.succ)]
    simp only [modeMidProd_apply, getMidIdx_consUpdate0, updateMidIdx_consUpdate0]
    symm
    rw [← (Fin.consEquiv ιm).sum_comp]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun jm_tail _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hcomm : T i₁ (Fin.cons j₀ jm_tail) iD * (Am 0 (km 0) j₀ : ℍ[ℝ]) =
        (Am 0 (km 0) j₀ : ℍ[ℝ]) * T i₁ (Fin.cons j₀ jm_tail) iD :=
      (quat_coe_comm (Am 0 (km 0) j₀) _).symm
    rw [hcomm, ← mul_assoc, ← Quaternion.coe_mul, mul_comm (∏ x : Fin d, _)]

/-- Change-of-basis equation rewritten as successive $n$-mode products across all $D = d + 2$
modes. -/
theorem toArray_changeOfBasis_eq_modeProd
    {S₁ : Type*} {d : ℕ} {S_mid : Fin d → Type*} {S_last : Type*}
    [AddCommGroup S₁] [Module ℍ[ℝ] S₁]
    [∀ k, AddCommGroup (S_mid k)] [∀ k, Module ℝ (S_mid k)]
    [AddCommGroup S_last] [Module ℍ[ℝ]ᵐᵒᵖ S_last]
    {ι₁ κ₁ : Type*} {ιm κm : Fin d → Type u} {ιD κD : Type*}
    [Fintype ι₁] [∀ k, Fintype (ιm k)] [Fintype ιD]
    (f : HRMultilinearForm S₁ S_mid S_last)
    (b₁ : Module.Basis ι₁ ℍ[ℝ] S₁) (b₁' : Module.Basis κ₁ ℍ[ℝ] S₁)
    (bm : ∀ k, Module.Basis (ιm k) ℝ (S_mid k)) (bm' : ∀ k, Module.Basis (κm k) ℝ (S_mid k))
    (bD : Module.Basis ιD ℍ[ℝ]ᵐᵒᵖ S_last) (bD' : Module.Basis κD ℍ[ℝ]ᵐᵒᵖ S_last)
    (A₁ : Matrix κ₁ ι₁ ℍ[ℝ]) (Am : ∀ k, Matrix (κm k) (ιm k) ℝ) (AD : Matrix κD ιD ℍ[ℝ])
    (hb₁ : ∀ i₁, b₁' i₁ = ∑ j₁ : ι₁, A₁ i₁ j₁ • b₁ j₁)
    (hbm : ∀ k ik, bm' k ik = ∑ jk : ιm k, Am k ik jk • bm k jk)
    (hbD : ∀ iD, bD' iD = ∑ jD : ιD, MulOpposite.op (AD iD jD) • bD jD) :
    f.toArray b₁' bm' bD' =
      modeLastProd (modeMidProdAll (modeOneProd (f.toArray b₁ bm bD) A₁) Am) AD := by
  funext i₁ im iD
  rw [f.toArray_changeOfBasis b₁ b₁' bm bm' bD bD' A₁ Am AD hb₁ hbm hbD]
  simp only [modeLastProd_apply, modeMidProdAll_apply, modeOneProd_apply, Finset.mul_sum,
    Finset.sum_mul]
  symm
  trans ∑ jD : ιD, ∑ j₁ : ι₁, ∑ jm : (∀ k, ιm k),
      ((∏ k : Fin d, Am k (im k) (jm k) : ℝ) : ℍ[ℝ]) *
        (A₁ i₁ j₁ * f.toArray b₁ bm bD j₁ jm jD) * AD iD jD
  · exact Finset.sum_congr rfl fun jD _ ↦ Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jm _ ↦ Finset.sum_congr rfl fun jD _ ↦ ?_
  have hcomm : ((∏ k : Fin d, Am k (im k) (jm k) : ℝ) : ℍ[ℝ]) * A₁ i₁ j₁ =
      A₁ i₁ j₁ * ((∏ k : Fin d, Am k (im k) (jm k) : ℝ) : ℍ[ℝ]) :=
    Algebra.commutes (∏ k : Fin d, Am k (im k) (jm k)) (A₁ i₁ j₁)
  rw [← mul_assoc _ (A₁ i₁ j₁), hcomm]

end ModeProducts

/-! ### 4. Third-order quaternion tensors, slices, unfoldings, and Tucker format -/

section ThirdOrderTucker

variable {m₁ m₂ m₃ f₁ f₂ f₃ g₁ g₂ g₃ : Type*}

/-- A third-order quaternion tensor `m₁ → m₂ → m₃ → ℍ[ℝ]`. -/
abbrev QuatTensor3 (m₁ m₂ m₃ : Type*) : Type _ := m₁ → m₂ → m₃ → ℍ[ℝ]

/-- Equivalence identifying `QuatTensor3 m₁ m₂ m₃` with `QuatArray m₁ (fun _ : Fin 1 ↦ m₂) m₃`. -/
def quatTensor3EquivQuatArray (m₁ m₂ m₃ : Type*) :
    QuatTensor3 m₁ m₂ m₃ ≃ QuatArray m₁ (fun _ : Fin 1 ↦ m₂) m₃ where
  toFun T i₁ im i₃ := T i₁ (im 0) i₃
  invFun A i₁ i₂ i₃ := A i₁ (fun _ ↦ i₂) i₃
  left_inv _ := rfl
  right_inv A := funext fun i₁ ↦ funext fun im ↦ funext fun i₃ ↦
    congrArg (fun g ↦ A i₁ g i₃) (funext fun k ↦ congrArg im (Subsingleton.elim 0 k))

@[simp] theorem quatTensor3EquivQuatArray_apply
    (T : QuatTensor3 m₁ m₂ m₃) (i₁ : m₁) (im : Fin 1 → m₂) (i₃ : m₃) :
    quatTensor3EquivQuatArray m₁ m₂ m₃ T i₁ im i₃ = T i₁ (im 0) i₃ := rfl

@[simp] theorem quatTensor3EquivQuatArray_symm_apply
    (A : QuatArray m₁ (fun _ : Fin 1 ↦ m₂) m₃) (i₁ : m₁) (i₂ : m₂) (i₃ : m₃) :
    (quatTensor3EquivQuatArray m₁ m₂ m₃).symm A i₁ i₂ i₃ = A i₁ (fun _ ↦ i₂) i₃ := rfl

/-- Mode-1 (direct quaternion) product on `QuatTensor3`. -/
def mode1Prod [Fintype f₁] (S : QuatTensor3 f₁ m₂ m₃) (A : Matrix m₁ f₁ ℍ[ℝ]) :
    QuatTensor3 m₁ m₂ m₃ :=
  fun i₁ i₂ i₃ ↦ ∑ r₁ : f₁, A i₁ r₁ * S r₁ i₂ i₃

theorem mode1Prod_def [Fintype f₁] (S : QuatTensor3 f₁ m₂ m₃) (A : Matrix m₁ f₁ ℍ[ℝ]) :
    mode1Prod S A = fun i₁ i₂ i₃ ↦ ∑ r₁ : f₁, A i₁ r₁ * S r₁ i₂ i₃ := rfl

@[simp] theorem mode1Prod_apply [Fintype f₁] (S : QuatTensor3 f₁ m₂ m₃) (A : Matrix m₁ f₁ ℍ[ℝ])
    (i₁ : m₁) (i₂ : m₂) (i₃ : m₃) :
    mode1Prod S A i₁ i₂ i₃ = ∑ r₁ : f₁, A i₁ r₁ * S r₁ i₂ i₃ := rfl

/-- Mode-2 (real) product on `QuatTensor3`. -/
def mode2Prod [Fintype f₂] (S : QuatTensor3 m₁ f₂ m₃) (B : Matrix m₂ f₂ ℝ) :
    QuatTensor3 m₁ m₂ m₃ :=
  fun i₁ i₂ i₃ ↦ ∑ r₂ : f₂, S i₁ r₂ i₃ * (B i₂ r₂ : ℍ[ℝ])

theorem mode2Prod_def [Fintype f₂] (S : QuatTensor3 m₁ f₂ m₃) (B : Matrix m₂ f₂ ℝ) :
    mode2Prod S B = fun i₁ i₂ i₃ ↦ ∑ r₂ : f₂, S i₁ r₂ i₃ * (B i₂ r₂ : ℍ[ℝ]) := rfl

@[simp] theorem mode2Prod_apply [Fintype f₂] (S : QuatTensor3 m₁ f₂ m₃) (B : Matrix m₂ f₂ ℝ)
    (i₁ : m₁) (i₂ : m₂) (i₃ : m₃) :
    mode2Prod S B i₁ i₂ i₃ = ∑ r₂ : f₂, S i₁ r₂ i₃ * (B i₂ r₂ : ℍ[ℝ]) := rfl

/-- Mode-3 (reverse quaternion) product on `QuatTensor3`. -/
def mode3Prod [Fintype f₃] (S : QuatTensor3 m₁ m₂ f₃) (C : Matrix m₃ f₃ ℍ[ℝ]) :
    QuatTensor3 m₁ m₂ m₃ :=
  fun i₁ i₂ i₃ ↦ ∑ r₃ : f₃, S i₁ i₂ r₃ * C i₃ r₃

theorem mode3Prod_def [Fintype f₃] (S : QuatTensor3 m₁ m₂ f₃) (C : Matrix m₃ f₃ ℍ[ℝ]) :
    mode3Prod S C = fun i₁ i₂ i₃ ↦ ∑ r₃ : f₃, S i₁ i₂ r₃ * C i₃ r₃ := rfl

@[simp] theorem mode3Prod_apply [Fintype f₃] (S : QuatTensor3 m₁ m₂ f₃) (C : Matrix m₃ f₃ ℍ[ℝ])
    (i₁ : m₁) (i₂ : m₂) (i₃ : m₃) :
    mode3Prod S C i₁ i₂ i₃ = ∑ r₃ : f₃, S i₁ i₂ r₃ * C i₃ r₃ := rfl

/-- Bridge relating `mode1Prod` on `QuatTensor3` to `modeOneProd` on `QuatArray`. -/
theorem quatTensor3EquivQuatArray_mode1Prod [Fintype f₁]
    (S : QuatTensor3 f₁ m₂ m₃) (A : Matrix m₁ f₁ ℍ[ℝ]) :
    quatTensor3EquivQuatArray m₁ m₂ m₃ (mode1Prod S A) =
      modeOneProd (quatTensor3EquivQuatArray f₁ m₂ m₃ S) A := rfl

/-- Bridge relating `mode2Prod` on `QuatTensor3` to `modeMidProd` at mode `0 : Fin 1`. -/
theorem modeMidProd_quatTensor3EquivQuatArray.{u} {m₂' f₂' : Type u} [Fintype f₂']
    (S : QuatTensor3 m₁ f₂' m₃) (B : Matrix m₂' f₂' ℝ)
    (i₁ : m₁) (im : ∀ j : Fin 1, updateType (fun _ : Fin 1 ↦ f₂') 0 m₂' j) (i₃ : m₃) :
    modeMidProd (quatTensor3EquivQuatArray m₁ f₂' m₃ S) 0 B i₁ im i₃ =
      mode2Prod S B i₁ (getMidIdx 0 im) i₃ := by
  simp

/-- Bridge relating `mode3Prod` on `QuatTensor3` to `modeLastProd` on `QuatArray`. -/
theorem quatTensor3EquivQuatArray_mode3Prod [Fintype f₃]
    (S : QuatTensor3 m₁ m₂ f₃) (C : Matrix m₃ f₃ ℍ[ℝ]) :
    quatTensor3EquivQuatArray m₁ m₂ m₃ (mode3Prod S C) =
      modeLastProd (quatTensor3EquivQuatArray m₁ m₂ f₃ S) C := rfl

/-- Commutativity between `mode1Prod` and `mode2Prod`. -/
theorem mode2Prod_mode1Prod [Fintype f₁] [Fintype f₂]
    (S : QuatTensor3 f₁ f₂ m₃) (A : Matrix m₁ f₁ ℍ[ℝ]) (B : Matrix m₂ f₂ ℝ) :
    mode2Prod (mode1Prod S A) B = mode1Prod (mode2Prod S B) A := by
  funext i₁ i₂ i₃
  simp only [mode2Prod_apply, mode1Prod_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Commutativity between `mode1Prod` and `mode3Prod`. -/
theorem mode3Prod_mode1Prod [Fintype f₁] [Fintype f₃]
    (S : QuatTensor3 f₁ m₂ f₃) (A : Matrix m₁ f₁ ℍ[ℝ]) (C : Matrix m₃ f₃ ℍ[ℝ]) :
    mode3Prod (mode1Prod S A) C = mode1Prod (mode3Prod S C) A := by
  funext i₁ i₂ i₃
  simp only [mode3Prod_apply, mode1Prod_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Commutativity between `mode2Prod` and `mode3Prod`. -/
theorem mode3Prod_mode2Prod [Fintype f₂] [Fintype f₃]
    (S : QuatTensor3 m₁ f₂ f₃) (B : Matrix m₂ f₂ ℝ) (C : Matrix m₃ f₃ ℍ[ℝ]) :
    mode3Prod (mode2Prod S B) C = mode2Prod (mode3Prod S C) B := by
  funext i₁ i₂ i₃
  simp only [mode3Prod_apply, mode2Prod_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₃ _ ↦ ?_
  rw [mul_assoc, mul_assoc, quat_coe_comm]

/-- Composition of successive `mode1Prod` operations. -/
theorem mode1Prod_mode1Prod [Fintype f₁] [Fintype g₁]
    (S : QuatTensor3 f₁ m₂ m₃) (A₁ : Matrix g₁ f₁ ℍ[ℝ]) (A₂ : Matrix m₁ g₁ ℍ[ℝ]) :
    mode1Prod (mode1Prod S A₁) A₂ = mode1Prod S (A₂ * A₁) := by
  funext i₁ i₂ i₃
  simp only [mode1Prod_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Composition of successive `mode2Prod` operations. -/
theorem mode2Prod_mode2Prod [Fintype f₂] [Fintype g₂]
    (S : QuatTensor3 m₁ f₂ m₃) (B₁ : Matrix g₂ f₂ ℝ) (B₂ : Matrix m₂ g₂ ℝ) :
    mode2Prod (mode2Prod S B₁) B₂ = mode2Prod S (B₂ * B₁) := by
  funext i₁ i₂ i₃
  simp only [mode2Prod_apply, Matrix.mul_apply, quat_coe_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [mul_assoc, ← Quaternion.coe_mul, mul_comm (B₁ s₂ r₂)]

/-- Composition of successive `mode3Prod` operations. -/
theorem mode3Prod_mode3Prod [Fintype f₃] [Fintype g₃]
    (S : QuatTensor3 m₁ m₂ f₃) (C₁ : Matrix g₃ f₃ ℍ[ℝ]) (C₂ : Matrix m₃ g₃ ℍ[ℝ]) :
    mode3Prod (mode3Prod S C₁) C₂ = mode3Prod S (reverseMul C₂ C₁) := by
  funext i₁ i₂ i₃
  simp only [mode3Prod_apply, reverseMul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Third-order Tucker format `⟦S; A, B, C⟧ = S ×₁^D A ×₂ B ×₃^R C` of a quaternion core tensor
`S` with factor matrices `A : Matrix m₁ f₁ ℍ[ℝ]`, `B : Matrix m₂ f₂ ℝ`, and
`C : Matrix m₃ f₃ ℍ[ℝ]`. -/
def tucker [Fintype f₁] [Fintype f₂] [Fintype f₃]
    (S : QuatTensor3 f₁ f₂ f₃) (A : Matrix m₁ f₁ ℍ[ℝ])
    (B : Matrix m₂ f₂ ℝ) (C : Matrix m₃ f₃ ℍ[ℝ]) : QuatTensor3 m₁ m₂ m₃ :=
  mode3Prod (mode2Prod (mode1Prod S A) B) C

theorem tucker_def [Fintype f₁] [Fintype f₂] [Fintype f₃]
    (S : QuatTensor3 f₁ f₂ f₃) (A : Matrix m₁ f₁ ℍ[ℝ])
    (B : Matrix m₂ f₂ ℝ) (C : Matrix m₃ f₃ ℍ[ℝ]) :
    tucker S A B C = mode3Prod (mode2Prod (mode1Prod S A) B) C := rfl

/-- Entrywise expansion of a tensor in Tucker format `⟦S; A, B, C⟧`. -/
@[simp] theorem tucker_apply [Fintype f₁] [Fintype f₂] [Fintype f₃]
    (S : QuatTensor3 f₁ f₂ f₃) (A : Matrix m₁ f₁ ℍ[ℝ])
    (B : Matrix m₂ f₂ ℝ) (C : Matrix m₃ f₃ ℍ[ℝ])
    (i₁ : m₁) (i₂ : m₂) (i₃ : m₃) :
    tucker S A B C i₁ i₂ i₃ =
      ∑ r₁ : f₁, ∑ r₂ : f₂, ∑ r₃ : f₃,
        A i₁ r₁ * (B i₂ r₂ : ℍ[ℝ]) * S r₁ r₂ r₃ * C i₃ r₃ := by
  simp only [tucker, mode3Prod_apply, mode2Prod_apply, mode1Prod_apply, Finset.sum_mul]
  trans ∑ r₃ : f₃, ∑ r₁ : f₁, ∑ r₂ : f₂,
      A i₁ r₁ * S r₁ r₂ r₃ * (B i₂ r₂ : ℍ[ℝ]) * C i₃ r₃
  · exact Finset.sum_congr rfl fun r₃ _ ↦ Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₃ _ ↦ ?_
  have hcomm : S r₁ r₂ r₃ * (B i₂ r₂ : ℍ[ℝ]) = (B i₂ r₂ : ℍ[ℝ]) * S r₁ r₂ r₃ :=
    (quat_coe_comm (B i₂ r₂) (S r₁ r₂ r₃)).symm
  rw [mul_assoc (A i₁ r₁) (S r₁ r₂ r₃), hcomm, ← mul_assoc (A i₁ r₁)]

/-- Mode-1 matrix unfolding `T_{(1)} ∈ ℍ^{m₁ × (m₃ × m₂)}` of a third-order quaternion tensor
(following the Kolda–Bader ordering so that column `(i₃, i₂)` holds entry `T i₁ i₂ i₃`). -/
def unfold1 (T : QuatTensor3 m₁ m₂ m₃) : Matrix m₁ (m₃ × m₂) ℍ[ℝ] :=
  Matrix.of fun i₁ p ↦ T i₁ p.2 p.1

theorem unfold1_def (T : QuatTensor3 m₁ m₂ m₃) :
    unfold1 T = Matrix.of fun i₁ p ↦ T i₁ p.2 p.1 := rfl

@[simp] theorem unfold1_apply (T : QuatTensor3 m₁ m₂ m₃) (i₁ : m₁) (p : m₃ × m₂) :
    unfold1 T i₁ p = T i₁ p.2 p.1 := rfl

@[simp] theorem unfold1_inj {T₁ T₂ : QuatTensor3 m₁ m₂ m₃} :
    unfold1 T₁ = unfold1 T₂ ↔ T₁ = T₂ :=
  ⟨fun h ↦ funext fun i₁ ↦ funext fun i₂ ↦ funext fun i₃ ↦ congr_fun₂ h i₁ (i₃, i₂),
    fun h ↦ h ▸ rfl⟩

/-- Mode-2 matrix unfolding `T_{(2)} ∈ ℍ^{m₂ × (m₃ × m₁)}` of a third-order quaternion tensor
(column `(i₃, i₁)` holds entry `T i₁ i₂ i₃`). -/
def unfold2 (T : QuatTensor3 m₁ m₂ m₃) : Matrix m₂ (m₃ × m₁) ℍ[ℝ] :=
  Matrix.of fun i₂ p ↦ T p.2 i₂ p.1

theorem unfold2_def (T : QuatTensor3 m₁ m₂ m₃) :
    unfold2 T = Matrix.of fun i₂ p ↦ T p.2 i₂ p.1 := rfl

@[simp] theorem unfold2_apply (T : QuatTensor3 m₁ m₂ m₃) (i₂ : m₂) (p : m₃ × m₁) :
    unfold2 T i₂ p = T p.2 i₂ p.1 := rfl

@[simp] theorem unfold2_inj {T₁ T₂ : QuatTensor3 m₁ m₂ m₃} :
    unfold2 T₁ = unfold2 T₂ ↔ T₁ = T₂ :=
  ⟨fun h ↦ funext fun i₁ ↦ funext fun i₂ ↦ funext fun i₃ ↦ congr_fun₂ h i₂ (i₃, i₁),
    fun h ↦ h ▸ rfl⟩

/-- Mode-3 matrix unfolding `T_{(3)} ∈ ℍ^{m₃ × (m₂ × m₁)}` of a third-order quaternion tensor
(column `(i₂, i₁)` holds entry `T i₁ i₂ i₃`). -/
def unfold3 (T : QuatTensor3 m₁ m₂ m₃) : Matrix m₃ (m₂ × m₁) ℍ[ℝ] :=
  Matrix.of fun i₃ p ↦ T p.2 p.1 i₃

theorem unfold3_def (T : QuatTensor3 m₁ m₂ m₃) :
    unfold3 T = Matrix.of fun i₃ p ↦ T p.2 p.1 i₃ := rfl

@[simp] theorem unfold3_apply (T : QuatTensor3 m₁ m₂ m₃) (i₃ : m₃) (p : m₂ × m₁) :
    unfold3 T i₃ p = T p.2 p.1 i₃ := rfl

@[simp] theorem unfold3_inj {T₁ T₂ : QuatTensor3 m₁ m₂ m₃} :
    unfold3 T₁ = unfold3 T₂ ↔ T₁ = T₂ :=
  ⟨fun h ↦ funext fun i₁ ↦ funext fun i₂ ↦ funext fun i₃ ↦ congr_fun₂ h i₃ (i₂, i₁),
    fun h ↦ h ▸ rfl⟩

/-- First-mode unfolding of a third-order tensor in Tucker format:
`T_{(1)} = A ·_D S_{(1)} ·_D (C ⊗ B)ᵀ`. -/
theorem unfold1_tucker [Fintype f₁] [Fintype f₂] [Fintype f₃]
    (S : QuatTensor3 f₁ f₂ f₃) (A : Matrix m₁ f₁ ℍ[ℝ])
    (B : Matrix m₂ f₂ ℝ) (C : Matrix m₃ f₃ ℍ[ℝ]) :
    unfold1 (tucker S A B C) =
      directMul (directMul A (unfold1 S)) (directKron C (B.map Quaternion.coe))ᵀ := by
  refine Matrix.ext fun i₁ ⟨i₃, i₂⟩ ↦ ?_
  simp only [unfold1_apply, tucker_apply, directMul_apply, Matrix.transpose_apply,
    directKron_apply, Matrix.map_apply, Fintype.sum_prod_type, Finset.sum_mul]
  conv_lhs =>
    arg 2; ext r₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₃ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦ ?_
  have hcomm₁ : S r₁ r₂ r₃ * (B i₂ r₂ : ℍ[ℝ]) = (B i₂ r₂ : ℍ[ℝ]) * S r₁ r₂ r₃ :=
    (quat_coe_comm (B i₂ r₂) (S r₁ r₂ r₃)).symm
  have hcomm₂ : C i₃ r₃ * (B i₂ r₂ : ℍ[ℝ]) = (B i₂ r₂ : ℍ[ℝ]) * C i₃ r₃ :=
    (quat_coe_comm (B i₂ r₂) (C i₃ r₃)).symm
  rw [hcomm₂, ← mul_assoc (A i₁ r₁ * S r₁ r₂ r₃), mul_assoc (A i₁ r₁), ← hcomm₁]
  simp only [mul_assoc]

/-- Third-mode unfolding of a third-order tensor in Tucker format:
`T_{(3)} = C ·_R S_{(3)} ·_R (B ⊗ A)ᵀ`. -/
theorem unfold3_tucker [Fintype f₁] [Fintype f₂] [Fintype f₃]
    (S : QuatTensor3 f₁ f₂ f₃) (A : Matrix m₁ f₁ ℍ[ℝ])
    (B : Matrix m₂ f₂ ℝ) (C : Matrix m₃ f₃ ℍ[ℝ]) :
    unfold3 (tucker S A B C) =
      reverseMul (reverseMul C (unfold3 S)) (directKron (B.map Quaternion.coe) A)ᵀ := by
  refine Matrix.ext fun i₃ ⟨i₂, i₁⟩ ↦ ?_
  simp only [unfold3_apply, tucker_apply, reverseMul_apply, Matrix.transpose_apply,
    directKron_apply, Matrix.map_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦
    Finset.sum_congr rfl fun r₃ _ ↦ ?_
  have hcomm : (B i₂ r₂ : ℍ[ℝ]) * A i₁ r₁ = A i₁ r₁ * (B i₂ r₂ : ℍ[ℝ]) :=
    quat_coe_comm (B i₂ r₂) (A i₁ r₁)
  rw [hcomm, mul_assoc, mul_assoc]

/-- Embed a real-valued third-order tensor `m₁ → m₂ → m₃ → ℝ` into `QuatTensor3 m₁ m₂ m₃`. -/
def ofRealTensor3 (S : m₁ → m₂ → m₃ → ℝ) : QuatTensor3 m₁ m₂ m₃ :=
  fun i₁ i₂ i₃ ↦ (S i₁ i₂ i₃ : ℍ[ℝ])

theorem ofRealTensor3_def (S : m₁ → m₂ → m₃ → ℝ) :
    ofRealTensor3 S = fun i₁ i₂ i₃ ↦ (S i₁ i₂ i₃ : ℍ[ℝ]) := rfl

@[simp] theorem ofRealTensor3_apply (S : m₁ → m₂ → m₃ → ℝ) (i₁ : m₁) (i₂ : m₂) (i₃ : m₃) :
    ofRealTensor3 S i₁ i₂ i₃ = (S i₁ i₂ i₃ : ℍ[ℝ]) := rfl

/-- Second-mode unfolding of a third-order Tucker tensor with a real-valued core tensor `S`:
`T_{(2)} = B S_{(2)} (C ⊗_R A)ᵀ`. -/
theorem unfold2_tucker_ofReal [Fintype f₁] [Fintype f₂] [Fintype f₃]
    (S : f₁ → f₂ → f₃ → ℝ) (A : Matrix m₁ f₁ ℍ[ℝ])
    (B : Matrix m₂ f₂ ℝ) (C : Matrix m₃ f₃ ℍ[ℝ]) :
    unfold2 (tucker (ofRealTensor3 S) A B C) =
      directMul (directMul (B.map Quaternion.coe) (unfold2 (ofRealTensor3 S)))
        (reverseKron C A)ᵀ := by
  refine Matrix.ext fun i₂ ⟨i₃, i₁⟩ ↦ ?_
  simp only [unfold2_apply, tucker_apply, ofRealTensor3_apply, directMul_apply,
    Matrix.transpose_apply, reverseKron_apply, Matrix.map_apply, Fintype.sum_prod_type,
    Finset.sum_mul]
  conv_lhs =>
    arg 2; ext r₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₃ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦
    Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have h1 : A i₁ r₁ * (B i₂ r₂ : ℍ[ℝ]) = (B i₂ r₂ : ℍ[ℝ]) * A i₁ r₁ :=
    (quat_coe_comm (B i₂ r₂) (A i₁ r₁)).symm
  have h2 : A i₁ r₁ * (S r₁ r₂ r₃ : ℍ[ℝ]) = (S r₁ r₂ r₃ : ℍ[ℝ]) * A i₁ r₁ :=
    (quat_coe_comm (S r₁ r₂ r₃) (A i₁ r₁)).symm
  rw [h1, mul_assoc (B i₂ r₂ : ℍ[ℝ]), h2, mul_assoc, mul_assoc, mul_assoc]

/-- The `i₁`-th horizontal slice `T_{i₁::} ∈ ℍ^{m₂ × m₃}` of a third-order quaternion tensor. -/
def horizSlice (T : QuatTensor3 m₁ m₂ m₃) (i₁ : m₁) : Matrix m₂ m₃ ℍ[ℝ] :=
  Matrix.of fun i₂ i₃ ↦ T i₁ i₂ i₃

theorem horizSlice_def (T : QuatTensor3 m₁ m₂ m₃) (i₁ : m₁) :
    horizSlice T i₁ = Matrix.of fun i₂ i₃ ↦ T i₁ i₂ i₃ := rfl

@[simp] theorem horizSlice_apply (T : QuatTensor3 m₁ m₂ m₃) (i₁ : m₁) (i₂ : m₂) (i₃ : m₃) :
    horizSlice T i₁ i₂ i₃ = T i₁ i₂ i₃ := rfl

/-- The `i₂`-th lateral slice `T_{:i₂:} ∈ ℍ^{m₁ × m₃}` of a third-order quaternion tensor. -/
def latSlice (T : QuatTensor3 m₁ m₂ m₃) (i₂ : m₂) : Matrix m₁ m₃ ℍ[ℝ] :=
  Matrix.of fun i₁ i₃ ↦ T i₁ i₂ i₃

theorem latSlice_def (T : QuatTensor3 m₁ m₂ m₃) (i₂ : m₂) :
    latSlice T i₂ = Matrix.of fun i₁ i₃ ↦ T i₁ i₂ i₃ := rfl

@[simp] theorem latSlice_apply (T : QuatTensor3 m₁ m₂ m₃) (i₂ : m₂) (i₁ : m₁) (i₃ : m₃) :
    latSlice T i₂ i₁ i₃ = T i₁ i₂ i₃ := rfl

/-- The `i₃`-th frontal slice `T_{::i₃} ∈ ℍ^{m₁ × m₂}` of a third-order quaternion tensor. -/
def frontSlice (T : QuatTensor3 m₁ m₂ m₃) (i₃ : m₃) : Matrix m₁ m₂ ℍ[ℝ] :=
  Matrix.of fun i₁ i₂ ↦ T i₁ i₂ i₃

theorem frontSlice_def (T : QuatTensor3 m₁ m₂ m₃) (i₃ : m₃) :
    frontSlice T i₃ = Matrix.of fun i₁ i₂ ↦ T i₁ i₂ i₃ := rfl

@[simp] theorem frontSlice_apply (T : QuatTensor3 m₁ m₂ m₃) (i₃ : m₃) (i₁ : m₁) (i₂ : m₂) :
    frontSlice T i₃ i₁ i₂ = T i₁ i₂ i₃ := rfl

/-- Non-vacuity witness: a genuinely non-real third-order Tucker decomposition whose core and
mode-1/mode-3 factors are non-commuting pure quaternions. -/
theorem exists_nonreal_tucker_witness :
    ∃ (S : QuatTensor3 (Fin 1) (Fin 1) (Fin 1))
      (A : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℍ[ℝ]),
      A 0 0 * S 0 0 0 ≠ S 0 0 0 * A 0 0 ∧
      tucker S A B C 0 0 0 = -1 := by
  refine ⟨fun _ _ _ ↦ ⟨0, 0, 1, 0⟩, Matrix.of fun _ _ ↦ ⟨0, 1, 0, 0⟩,
    Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ ⟨0, 0, 0, 1⟩, ?_, ?_⟩
  · intro h
    have hk := congrArg QuaternionAlgebra.imK h
    norm_num at hk
  · ext <;> simp

/-- Sharpness witness showing that the real-core hypothesis in `unfold2_tucker_ofReal` is
essential: for a non-real core `S = j` with `A = i`, `B = 1`, `C = k`, `unfold2 (tucker S A B C)`
differs from `B S_{(2)} (C ⊗_R A)ᵀ`. -/
theorem exists_unfold2_tucker_ne_of_nonreal_core :
    ∃ (S : QuatTensor3 (Fin 1) (Fin 1) (Fin 1))
      (A : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℍ[ℝ]),
      unfold2 (tucker S A B C) ≠
        directMul (directMul (B.map Quaternion.coe) (unfold2 S)) (reverseKron C A)ᵀ := by
  refine ⟨fun _ _ _ ↦ ⟨0, 0, 1, 0⟩, Matrix.of fun _ _ ↦ ⟨0, 1, 0, 0⟩,
    Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ ⟨0, 0, 0, 1⟩, fun h ↦ ?_⟩
  have h0 := congrArg QuaternionAlgebra.re (congr_fun₂ h 0 (0, 0))
  simp [unfold2_apply, tucker_apply, directMul_apply, reverseKron_apply] at h0
  norm_num at h0

end ThirdOrderTucker

end Papers.arxiv_2412_05409

end
