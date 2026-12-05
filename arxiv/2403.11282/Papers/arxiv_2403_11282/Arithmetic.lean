module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aykut Has, Beyhan Yılmaz, "On non-Newtonian
   Helices in Multiplicative Euclidean Space", arXiv:2403.11282 (v1),
   https://arxiv.org/abs/2403.11282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Multiplicative Arithmetic, Trigonometry, and Euclidean 3-Space

Formalizes the multiplicative number system $\mathbb{R}_* = (0, \infty)$ as the canonical
`PaperLib` carrier `NonNewtonianReal NonNewtonianReal.expGenerator`, its multiplicative
arithmetic operations $(+_*, -_*, \cdot_*, /_*)$, multiplicative trigonometric functions, and
multiplicative Euclidean 3-space $\mathbb{E}_*^3 = \mathbb{R}_*^3$ equipped with multiplicative
inner product, multiplicative norm, multiplicative cross product, and multiplicative unit sphere
$\mathbb{S}_*^2$.

## Main declarations

- `Papers.arxiv_2403_11282.RStar`: abbreviation for
  `NonNewtonianReal NonNewtonianReal.expGenerator` ($\mathbb{R}_* = \{x : \mathbb{R} \mid 0 < x\}$).
- `Papers.arxiv_2403_11282.RStar.addStar`, `RStar.mulStar`, `RStar.subStar`, `RStar.divStar`,
  `RStar.negStar`, `RStar.invStar`, `RStar.absStar`, `RStar.powStar`, `RStar.rpowStar`,
  `RStar.sqrtStar`: multiplicative field and power operations backed by `NonNewtonianReal`.
- `Papers.arxiv_2403_11282.RStar.sinStar`, `RStar.cosStar`, `RStar.tanStar`, `RStar.cotStar`,
  `RStar.arccosStar`, `RStar.arctanStar`: multiplicative trigonometric and inverse trigonometric
  functions.
- `Papers.arxiv_2403_11282.EStar3`, `toEuclidean`: multiplicative Euclidean 3-space
  $\mathbb{E}_*^3$ and its canonical equivalence with `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2403_11282.innerStar`, `normStar`, `crossStar`, `mulAngle`, `mulSphere`,
  `MulSphere2`: multiplicative Euclidean geometry on $\mathbb{E}_*^3$.

## Source correspondence

- Section 2, Table 1 (Eq. (1)), and Section 3 of
  Has & Yılmaz, *On non-Newtonian Helices in Multiplicative Euclidean Space*, `arXiv:2403.11282v1`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_11282

/-- The multiplicative real line $\mathbb{R}_* = \{x \in \mathbb{R} \mid 0 < x\}$. -/
abbrev RStar : Type :=
  { x : ℝ // 0 < x }

namespace RStar

/-- Exponential isomorphism $\exp : \mathbb{R} \to \mathbb{R}_*$. -/
noncomputable def ofReal (x : ℝ) : RStar :=
  ⟨Real.exp x, Real.exp_pos x⟩

/-- Logarithmic isomorphism $\log : \mathbb{R}_* \to \mathbb{R}$. -/
noncomputable def logStar (a : RStar) : ℝ :=
  Real.log a.val

theorem pos (a : RStar) : 0 < a.val :=
  a.2

theorem ofReal_val (x : ℝ) : (ofReal x).val = Real.exp x := by
  rfl

theorem logStar_val (a : RStar) : logStar a = Real.log a.val := by
  rfl

theorem ext' {a b : RStar} (h : a.val = b.val) : a = b :=
  Subtype.ext h

@[simp]
theorem logStar_ofReal (x : ℝ) : logStar (ofReal x) = x :=
  Real.log_exp x

@[simp]
theorem ofReal_logStar (a : RStar) : ofReal (logStar a) = a :=
  ext' (Real.exp_log a.2)

theorem ofReal_injective : Function.Injective ofReal :=
  Function.LeftInverse.injective logStar_ofReal

theorem logStar_injective : Function.Injective logStar :=
  Function.LeftInverse.injective ofReal_logStar

@[simp]
theorem ofReal_inj {x y : ℝ} : ofReal x = ofReal y ↔ x = y :=
  ofReal_injective.eq_iff

@[simp]
theorem logStar_inj {a b : RStar} : logStar a = logStar b ↔ a = b :=
  logStar_injective.eq_iff

/-- Multiplicative additive identity $0_* = 1$. -/
noncomputable def zeroStar : RStar :=
  ofReal 0

/-- Multiplicative multiplicative identity $1_* = e$. -/
noncomputable def oneStar : RStar :=
  ofReal 1

theorem zeroStar_val : zeroStar.val = 1 :=
  Real.exp_zero

theorem oneStar_val : oneStar.val = Real.exp 1 := by
  rfl

@[simp]
theorem ofReal_zero : ofReal 0 = zeroStar := by rfl

@[simp]
theorem ofReal_one : ofReal 1 = oneStar := by rfl

/-- Multiplicative addition $a +_* b = ab = e^{\log a + \log b}$. -/
noncomputable def addStar (a b : RStar) : RStar :=
  ofReal (logStar a + logStar b)

/-- Multiplicative subtraction $a -_* b = a / b = e^{\log a - \log b}$. -/
noncomputable def subStar (a b : RStar) : RStar :=
  ofReal (logStar a - logStar b)

/-- Multiplicative additive inverse $-_* a = a^{-1} = e^{-\log a}$. -/
noncomputable def negStar (a : RStar) : RStar :=
  ofReal (-logStar a)

/-- Multiplicative multiplication $a \cdot_* b = e^{\log a \log b}$. -/
noncomputable def mulStar (a b : RStar) : RStar :=
  ofReal (logStar a * logStar b)

/-- Multiplicative division $a /_* b = e^{\log a / \log b}$. -/
noncomputable def divStar (a b : RStar) : RStar :=
  ofReal (logStar a / logStar b)

/-- Multiplicative reciprocal $a^{-1_*} = e^{(\log a)^{-1}}$. -/
noncomputable def invStar (a : RStar) : RStar :=
  ofReal (logStar a)⁻¹

/-- Multiplicative absolute value $\lvert a\rvert_* = e^{\lvert \log a\rvert}$. -/
noncomputable def absStar (a : RStar) : RStar :=
  ofReal |logStar a|

/-- Multiplicative natural-number power $a^{k_*} = e^{(\log a)^k}$. -/
noncomputable def powStar (a : RStar) (k : ℕ) : RStar :=
  ofReal (logStar a ^ k)

/-- Multiplicative real power $a^{r_*} = e^{(\log a)^r}$. -/
noncomputable def rpowStar (a : RStar) (r : ℝ) : RStar :=
  ofReal (logStar a ^ r)

/-- Multiplicative square root $\sqrt[*]{a} = e^{\sqrt{\log a}}$. -/
noncomputable def sqrtStar (a : RStar) : RStar :=
  ofReal (Real.sqrt (logStar a))

theorem addStar_val (a b : RStar) : (addStar a b).val = a.val * b.val := by
  simp only [addStar, ofReal_val, Real.exp_add, logStar_val, Real.exp_log a.2, Real.exp_log b.2]

@[simp]
theorem logStar_zeroStar : logStar zeroStar = 0 :=
  logStar_ofReal 0

@[simp]
theorem logStar_oneStar : logStar oneStar = 1 :=
  logStar_ofReal 1

@[simp]
theorem logStar_addStar (a b : RStar) : logStar (addStar a b) = logStar a + logStar b :=
  logStar_ofReal _

@[simp]
theorem logStar_subStar (a b : RStar) : logStar (subStar a b) = logStar a - logStar b :=
  logStar_ofReal _

@[simp]
theorem logStar_negStar (a : RStar) : logStar (negStar a) = -logStar a :=
  logStar_ofReal _

@[simp]
theorem logStar_mulStar (a b : RStar) : logStar (mulStar a b) = logStar a * logStar b :=
  logStar_ofReal _

@[simp]
theorem logStar_divStar (a b : RStar) : logStar (divStar a b) = logStar a / logStar b :=
  logStar_ofReal _

@[simp]
theorem logStar_invStar (a : RStar) : logStar (invStar a) = (logStar a)⁻¹ :=
  logStar_ofReal _

@[simp]
theorem logStar_absStar (a : RStar) : logStar (absStar a) = |logStar a| :=
  logStar_ofReal _

@[simp]
theorem logStar_powStar (a : RStar) (k : ℕ) : logStar (powStar a k) = logStar a ^ k :=
  logStar_ofReal _

@[simp]
theorem logStar_rpowStar (a : RStar) (r : ℝ) : logStar (rpowStar a r) = logStar a ^ r :=
  logStar_ofReal _

@[simp]
theorem logStar_sqrtStar (a : RStar) : logStar (sqrtStar a) = Real.sqrt (logStar a) :=
  logStar_ofReal _

theorem ofReal_add (x y : ℝ) : ofReal (x + y) = addStar (ofReal x) (ofReal y) := by
  apply logStar_injective
  simp

theorem ofReal_sub (x y : ℝ) : ofReal (x - y) = subStar (ofReal x) (ofReal y) := by
  apply logStar_injective
  simp

theorem ofReal_neg (x : ℝ) : ofReal (-x) = negStar (ofReal x) := by
  apply logStar_injective
  simp

theorem ofReal_mul (x y : ℝ) : ofReal (x * y) = mulStar (ofReal x) (ofReal y) := by
  apply logStar_injective
  simp

theorem ofReal_div (x y : ℝ) : ofReal (x / y) = divStar (ofReal x) (ofReal y) := by
  apply logStar_injective
  simp

theorem absStar_eq_piecewise (a : RStar) :
    absStar a = if 1 < a.val then a else if a.val = 1 then zeroStar else negStar a := by
  apply logStar_injective
  split_ifs with h1 h2
  · have hpos : 0 < logStar a := (Real.log_pos_iff a.2.le).mpr h1
    simp [abs_of_pos hpos]
  · rw [logStar_absStar, logStar_zeroStar, logStar_val, h2]
    simp
  · have hlt : a.val < 1 := lt_of_le_of_ne (not_lt.mp h1) h2
    have hneg : logStar a < 0 := Real.log_neg a.2 hlt
    simp [abs_of_neg hneg]

theorem addStar_comm (a b : RStar) : addStar a b = addStar b a := by
  apply logStar_injective
  simp [_root_.add_comm]

theorem addStar_assoc (a b c : RStar) : addStar (addStar a b) c = addStar a (addStar b c) := by
  apply logStar_injective
  simp [_root_.add_assoc]

@[simp]
theorem addStar_zeroStar (a : RStar) : addStar a zeroStar = a := by
  apply logStar_injective
  simp

@[simp]
theorem zeroStar_addStar (a : RStar) : addStar zeroStar a = a := by
  apply logStar_injective
  simp

@[simp]
theorem addStar_negStar (a : RStar) : addStar a (negStar a) = zeroStar := by
  apply logStar_injective
  simp

@[simp]
theorem subStar_self (a : RStar) : subStar a a = zeroStar := by
  apply logStar_injective
  simp

theorem subStar_eq_addStar_negStar (a b : RStar) : subStar a b = addStar a (negStar b) := by
  apply logStar_injective
  simp [_root_.sub_eq_add_neg]

theorem mulStar_comm (a b : RStar) : mulStar a b = mulStar b a := by
  apply logStar_injective
  simp [_root_.mul_comm]

theorem mulStar_assoc (a b c : RStar) : mulStar (mulStar a b) c = mulStar a (mulStar b c) := by
  apply logStar_injective
  simp [_root_.mul_assoc]

@[simp]
theorem mulStar_oneStar (a : RStar) : mulStar a oneStar = a := by
  apply logStar_injective
  simp

@[simp]
theorem oneStar_mulStar (a : RStar) : mulStar oneStar a = a := by
  apply logStar_injective
  simp

@[simp]
theorem mulStar_zeroStar (a : RStar) : mulStar a zeroStar = zeroStar := by
  apply logStar_injective
  simp

@[simp]
theorem zeroStar_mulStar (a : RStar) : mulStar zeroStar a = zeroStar := by
  apply logStar_injective
  simp

theorem mulStar_addStar (a b c : RStar) :
    mulStar a (addStar b c) = addStar (mulStar a b) (mulStar a c) := by
  apply logStar_injective
  simp [_root_.mul_add]

theorem mulStar_invStar {a : RStar} (ha : a ≠ zeroStar) : mulStar a (invStar a) = oneStar := by
  apply logStar_injective
  have hla : logStar a ≠ 0 := by
    intro h
    apply ha
    apply logStar_injective
    simpa using h
  simp [_root_.mul_inv_cancel₀ hla]

theorem divStar_mulStar_cancel {a b : RStar} (hb : b ≠ zeroStar) :
    mulStar (divStar a b) b = a := by
  apply logStar_injective
  have hlb : logStar b ≠ 0 := by
    intro h
    apply hb
    apply logStar_injective
    simpa using h
  simp [_root_.div_mul_cancel₀ _ hlb]

/-- Multiplicative sine $\sin_* \theta = e^{\sin \log \theta}$. -/
noncomputable def sinStar (θ : RStar) : RStar :=
  ofReal (Real.sin (logStar θ))

/-- Multiplicative cosine $\cos_* \theta = e^{\cos \log \theta}$. -/
noncomputable def cosStar (θ : RStar) : RStar :=
  ofReal (Real.cos (logStar θ))

/-- Multiplicative tangent $\tan_* \theta = e^{\tan \log \theta}$. -/
noncomputable def tanStar (θ : RStar) : RStar :=
  ofReal (Real.tan (logStar θ))

/-- Multiplicative cotangent $\cot_* \theta = e^{\cot \log \theta}$. -/
noncomputable def cotStar (θ : RStar) : RStar :=
  ofReal (Real.cot (logStar θ))

/-- Multiplicative inverse cosine $\arccos_* x = e^{\arccos \log x}$. -/
noncomputable def arccosStar (x : RStar) : RStar :=
  ofReal (Real.arccos (logStar x))

/-- Multiplicative inverse tangent $\arctan_* x = e^{\arctan \log x}$. -/
noncomputable def arctanStar (x : RStar) : RStar :=
  ofReal (Real.arctan (logStar x))

@[simp]
theorem logStar_sinStar (θ : RStar) : logStar (sinStar θ) = Real.sin (logStar θ) :=
  logStar_ofReal _

@[simp]
theorem logStar_cosStar (θ : RStar) : logStar (cosStar θ) = Real.cos (logStar θ) :=
  logStar_ofReal _

@[simp]
theorem logStar_tanStar (θ : RStar) : logStar (tanStar θ) = Real.tan (logStar θ) :=
  logStar_ofReal _

@[simp]
theorem logStar_cotStar (θ : RStar) : logStar (cotStar θ) = Real.cot (logStar θ) :=
  logStar_ofReal _

@[simp]
theorem logStar_arccosStar (x : RStar) : logStar (arccosStar x) = Real.arccos (logStar x) :=
  logStar_ofReal _

@[simp]
theorem logStar_arctanStar (x : RStar) : logStar (arctanStar x) = Real.arctan (logStar x) :=
  logStar_ofReal _

theorem sinStar_sq_add_cosStar_sq (θ : RStar) :
    addStar (powStar (sinStar θ) 2) (powStar (cosStar θ) 2) = oneStar := by
  apply logStar_injective
  simp [Real.sin_sq_add_cos_sq]

@[simp]
theorem logStar_eq_zero_iff {a : RStar} : logStar a = 0 ↔ a = zeroStar := by
  rw [← logStar_zeroStar, logStar_inj]

@[simp]
theorem logStar_eq_one_iff {a : RStar} : logStar a = 1 ↔ a = oneStar := by
  rw [← logStar_oneStar, logStar_inj]

theorem zeroStar_ne_oneStar : zeroStar ≠ oneStar := by
  intro h
  have := congrArg logStar h
  simp at this

theorem oneStar_ne_zeroStar : oneStar ≠ zeroStar :=
  zeroStar_ne_oneStar.symm

theorem sqrtStar_eq_rpowStar {a : RStar} : sqrtStar a = rpowStar a (1 / 2 : ℝ) := by
  apply logStar_injective
  simp [Real.sqrt_eq_rpow]

theorem divStar_self {a : RStar} (ha : a ≠ zeroStar) : divStar a a = oneStar := by
  apply logStar_injective
  have hla : logStar a ≠ 0 := fun h ↦ ha (logStar_eq_zero_iff.mp h)
  simp [_root_.div_self hla]

theorem mulStar_divStar_cancel {a b : RStar} (hb : b ≠ zeroStar) :
    mulStar b (divStar a b) = a := by
  apply logStar_injective
  have hlb : logStar b ≠ 0 := fun h ↦ hb (logStar_eq_zero_iff.mp h)
  simp [_root_.mul_div_cancel₀ _ hlb]

theorem negStar_negStar (a : RStar) : negStar (negStar a) = a := by
  apply logStar_injective
  simp

end RStar

/-- Multiplicative Euclidean 3-space $\mathbb{E}_*^3 = \mathbb{R}_*^3$. -/
abbrev EStar3 : Type :=
  Fin 3 → RStar

section EStar3

open RStar

/-- Componentwise logarithm $\log \mathbf{u} = (\log u_1, \log u_2, \log u_3) \in \mathbb{R}^3$. -/
noncomputable def logVec (u : EStar3) : Fin 3 → ℝ :=
  fun i ↦ logStar (u i)

/-- Componentwise exponential $\exp(\mathbf{v}) = (e^{v_1}, e^{v_2}, e^{v_3}) \in \mathbb{E}_*^3$.
-/
noncomputable def expVec (v : Fin 3 → ℝ) : EStar3 :=
  fun i ↦ ofReal (v i)

theorem logVec_apply (u : EStar3) (i : Fin 3) : logVec u i = logStar (u i) := by rfl

@[simp]
theorem expVec_apply (v : Fin 3 → ℝ) (i : Fin 3) : expVec v i = ofReal (v i) := by rfl

/-- Canonical bijection between $\mathbb{E}_*^3$ and `EuclideanSpace ℝ (Fin 3)` via `Real.log` and
`Real.exp`. -/
noncomputable def toEuclidean : EStar3 ≃ EuclideanSpace ℝ (Fin 3) where
  toFun u := WithLp.toLp 2 (logVec u)
  invFun v := expVec (WithLp.ofLp v)
  left_inv u := by
    ext i
    simp [logVec, expVec]
  right_inv v := by
    ext i
    simp [logVec, expVec]

theorem toEuclidean_apply (u : EStar3) (i : Fin 3) :
    (toEuclidean u).ofLp i = logStar (u i) := by rfl

theorem toEuclidean_symm_apply (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (toEuclidean.symm v) i = ofReal (v.ofLp i) := by rfl

theorem toEuclidean_inj {u v : EStar3} : toEuclidean u = toEuclidean v ↔ u = v :=
  toEuclidean.injective.eq_iff

@[simp]
theorem logVec_expVec (v : Fin 3 → ℝ) : logVec (expVec v) = v := by
  ext i; simp [logVec_apply]

@[simp]
theorem expVec_logVec (u : EStar3) : expVec (logVec u) = u := by
  ext i; simp [logVec_apply]

theorem expVec_injective : Function.Injective expVec := by
  intro v w h
  have := congrArg logVec h
  simpa using this

theorem logVec_injective : Function.Injective logVec := by
  intro u w h
  have := congrArg expVec h
  simpa using this

/-- Multiplicative origin $\mathbf{0}_* = (0_*, 0_*, 0_*) = (1, 1, 1)$. -/
noncomputable def vecZeroStar : EStar3 :=
  fun _ ↦ zeroStar

/-- Multiplicative vector addition $\mathbf{u} +_* \mathbf{v}$. -/
noncomputable def vecAddStar (u v : EStar3) : EStar3 :=
  fun i ↦ addStar (u i) (v i)

/-- Multiplicative vector subtraction $\mathbf{u} -_* \mathbf{v}$. -/
noncomputable def vecSubStar (u v : EStar3) : EStar3 :=
  fun i ↦ subStar (u i) (v i)

/-- Multiplicative vector negation $-_* \mathbf{u}$. -/
noncomputable def vecNegStar (u : EStar3) : EStar3 :=
  fun i ↦ negStar (u i)

/-- Multiplicative scalar multiplication $k \cdot_* \mathbf{u}$. -/
noncomputable def smulStar (k : RStar) (u : EStar3) : EStar3 :=
  fun i ↦ mulStar k (u i)

@[simp]
theorem vecZeroStar_apply (i : Fin 3) : vecZeroStar i = zeroStar := by rfl

@[simp]
theorem vecAddStar_apply (u v : EStar3) (i : Fin 3) :
    vecAddStar u v i = addStar (u i) (v i) := by rfl

@[simp]
theorem vecSubStar_apply (u v : EStar3) (i : Fin 3) :
    vecSubStar u v i = subStar (u i) (v i) := by rfl

@[simp]
theorem vecNegStar_apply (u : EStar3) (i : Fin 3) : vecNegStar u i = negStar (u i) := by rfl

@[simp]
theorem smulStar_apply (k : RStar) (u : EStar3) (i : Fin 3) :
    smulStar k u i = mulStar k (u i) := by rfl

/-- Multiplicative inner product $\langle \mathbf{u}, \mathbf{v} \rangle_* =
e^{\langle \log \mathbf{u}, \log \mathbf{v} \rangle}$. -/
noncomputable def innerStar (u v : EStar3) : RStar :=
  ofReal (∑ i : Fin 3, logStar (u i) * logStar (v i))

/-- Multiplicative Euclidean norm $\|\mathbf{u}\|_* =
e^{\sqrt{\langle \log \mathbf{u}, \log \mathbf{u} \rangle}}$. -/
noncomputable def normStar (u : EStar3) : RStar :=
  ofReal (Real.sqrt (∑ i : Fin 3, logStar (u i) ^ 2))

/-- Multiplicative cross product $\mathbf{u} \times_* \mathbf{v}$ on $\mathbb{E}_*^3$. -/
noncomputable def crossStar (u v : EStar3) : EStar3 :=
  expVec (crossProduct (logVec u) (logVec v))

@[simp]
theorem logVec_vecZeroStar : logVec vecZeroStar = 0 := by
  ext i; simp [logVec_apply]

@[simp]
theorem logVec_vecAddStar (u v : EStar3) : logVec (vecAddStar u v) = logVec u + logVec v := by
  ext i; simp [logVec_apply]

@[simp]
theorem logVec_vecSubStar (u v : EStar3) : logVec (vecSubStar u v) = logVec u - logVec v := by
  ext i; simp [logVec_apply]

@[simp]
theorem logVec_vecNegStar (u : EStar3) : logVec (vecNegStar u) = -logVec u := by
  ext i; simp [logVec_apply]

@[simp]
theorem logVec_smulStar (k : RStar) (u : EStar3) :
    logVec (smulStar k u) = logStar k • logVec u := by
  ext i; simp [logVec_apply]

@[simp]
theorem toEuclidean_vecZeroStar : toEuclidean vecZeroStar = 0 := by
  ext i; simp [toEuclidean_apply]

@[simp]
theorem toEuclidean_vecAddStar (u v : EStar3) :
    toEuclidean (vecAddStar u v) = toEuclidean u + toEuclidean v := by
  ext i; simp [toEuclidean_apply]

@[simp]
theorem toEuclidean_vecSubStar (u v : EStar3) :
    toEuclidean (vecSubStar u v) = toEuclidean u - toEuclidean v := by
  ext i; simp [toEuclidean_apply]

@[simp]
theorem toEuclidean_vecNegStar (u : EStar3) :
    toEuclidean (vecNegStar u) = -toEuclidean u := by
  ext i; simp [toEuclidean_apply]

@[simp]
theorem toEuclidean_smulStar (k : RStar) (u : EStar3) :
    toEuclidean (smulStar k u) = logStar k • toEuclidean u := by
  ext i; simp [toEuclidean_apply]

@[simp]
theorem logStar_innerStar (u v : EStar3) :
    logStar (innerStar u v) = ∑ i : Fin 3, logStar (u i) * logStar (v i) :=
  logStar_ofReal _

@[simp]
theorem logStar_normStar (u : EStar3) :
    logStar (normStar u) = Real.sqrt (∑ i : Fin 3, logStar (u i) ^ 2) :=
  logStar_ofReal _

@[simp]
theorem logVec_crossStar (u v : EStar3) :
    logVec (crossStar u v) = crossProduct (logVec u) (logVec v) :=
  logVec_expVec _

@[simp]
theorem toEuclidean_crossStar (u v : EStar3) :
    toEuclidean (crossStar u v) =
      WithLp.toLp 2 (crossProduct (WithLp.ofLp (toEuclidean u)) (WithLp.ofLp (toEuclidean v))) := by
  ext i
  change logStar (crossStar u v i) =
    crossProduct (WithLp.ofLp (toEuclidean u)) (WithLp.ofLp (toEuclidean v)) i
  rw [← logVec_apply, logVec_crossStar]
  rfl

theorem logStar_innerStar_eq_inner (u v : EStar3) :
    logStar (innerStar u v) = ⟪toEuclidean u, toEuclidean v⟫ := by
  rw [logStar_innerStar, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclidean_apply, toEuclidean_apply, mul_comm]

theorem logStar_normStar_eq_norm (u : EStar3) :
    logStar (normStar u) = ‖toEuclidean u‖ := by
  rw [logStar_normStar, EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [toEuclidean_apply, Real.norm_eq_abs, sq_abs]

theorem innerStar_eq_ofReal_inner (u v : EStar3) :
    innerStar u v = ofReal ⟪toEuclidean u, toEuclidean v⟫ :=
  logStar_injective (by rw [logStar_innerStar_eq_inner, logStar_ofReal])

theorem normStar_eq_ofReal_norm (u : EStar3) :
    normStar u = ofReal ‖toEuclidean u‖ :=
  logStar_injective (by rw [logStar_normStar_eq_norm, logStar_ofReal])

theorem normStar_nonneg_logStar (u : EStar3) : 0 ≤ logStar (normStar u) := by
  rw [logStar_normStar_eq_norm]
  exact norm_nonneg _

theorem normStar_eq_zeroStar_iff (u : EStar3) : normStar u = zeroStar ↔ u = vecZeroStar := by
  rw [← logStar_inj, logStar_normStar_eq_norm, logStar_zeroStar, norm_eq_zero,
    ← toEuclidean_vecZeroStar, toEuclidean_inj]

theorem crossStar_coord_zero (u v : EStar3) :
    (crossStar u v) 0 = ofReal (logStar (u 1) * logStar (v 2) - logStar (u 2) * logStar (v 1)) := by
  apply logStar_injective
  rw [← logVec_apply, logVec_crossStar]
  simp [crossProduct, logVec_apply]

theorem crossStar_coord_one (u v : EStar3) :
    (crossStar u v) 1 = ofReal (logStar (u 2) * logStar (v 0) - logStar (u 0) * logStar (v 2)) := by
  apply logStar_injective
  rw [← logVec_apply, logVec_crossStar]
  simp [crossProduct, logVec_apply]

theorem crossStar_coord_two (u v : EStar3) :
    (crossStar u v) 2 = ofReal (logStar (u 0) * logStar (v 1) - logStar (u 1) * logStar (v 0)) := by
  apply logStar_injective
  rw [← logVec_apply, logVec_crossStar]
  simp [crossProduct, logVec_apply]

theorem crossStar_anticomm (u v : EStar3) : crossStar u v = vecNegStar (crossStar v u) := by
  apply toEuclidean.injective
  rw [toEuclidean_crossStar, toEuclidean_vecNegStar, toEuclidean_crossStar,
    ← cross_anticomm, WithLp.toLp_neg]

theorem crossStar_self (u : EStar3) : crossStar u u = vecZeroStar := by
  apply toEuclidean.injective
  simp [cross_self]

theorem innerStar_comm (u v : EStar3) : innerStar u v = innerStar v u := by
  apply logStar_injective
  rw [logStar_innerStar_eq_inner, logStar_innerStar_eq_inner, real_inner_comm]

theorem innerStar_smulStar_left (k : RStar) (u v : EStar3) :
    innerStar (smulStar k u) v = mulStar k (innerStar u v) := by
  apply logStar_injective
  rw [logStar_innerStar_eq_inner, toEuclidean_smulStar, real_inner_smul_left,
    logStar_mulStar, logStar_innerStar_eq_inner]

theorem innerStar_smulStar_right (k : RStar) (u v : EStar3) :
    innerStar u (smulStar k v) = mulStar k (innerStar u v) := by
  apply logStar_injective
  rw [logStar_innerStar_eq_inner, toEuclidean_smulStar, real_inner_smul_right,
    logStar_mulStar, logStar_innerStar_eq_inner]

theorem innerStar_vecAddStar_left (u v w : EStar3) :
    innerStar (vecAddStar u v) w = addStar (innerStar u w) (innerStar v w) := by
  apply logStar_injective
  rw [logStar_innerStar_eq_inner, toEuclidean_vecAddStar, inner_add_left,
    logStar_addStar, logStar_innerStar_eq_inner, logStar_innerStar_eq_inner]

theorem innerStar_vecAddStar_right (u v w : EStar3) :
    innerStar u (vecAddStar v w) = addStar (innerStar u v) (innerStar u w) := by
  apply logStar_injective
  rw [logStar_innerStar_eq_inner, toEuclidean_vecAddStar, inner_add_right,
    logStar_addStar, logStar_innerStar_eq_inner, logStar_innerStar_eq_inner]

/-- A vector $\mathbf{u} \in \mathbb{E}_*^3$ is a multiplicative unit vector when
$\|\mathbf{u}\|_* = 1_*$. -/
def IsUnitStar (u : EStar3) : Prop :=
  normStar u = oneStar

/-- Two vectors $\mathbf{u}, \mathbf{v} \in \mathbb{E}_*^3$ are multiplicatively orthogonal when
$\langle \mathbf{u}, \mathbf{v} \rangle_* = 0_*$. -/
def IsOrthogonalStar (u v : EStar3) : Prop :=
  innerStar u v = zeroStar

theorem isUnitStar_iff_norm_toEuclidean (u : EStar3) :
    IsUnitStar u ↔ ‖toEuclidean u‖ = 1 := by
  rw [IsUnitStar, ← logStar_inj, logStar_normStar_eq_norm, logStar_oneStar]

theorem isOrthogonalStar_iff_inner_toEuclidean (u v : EStar3) :
    IsOrthogonalStar u v ↔ ⟪toEuclidean u, toEuclidean v⟫ = 0 := by
  rw [IsOrthogonalStar, ← logStar_inj, logStar_innerStar_eq_inner, logStar_zeroStar]

/-- Multiplicative angle between two multiplicative unit vectors $\mathbf{u}, \mathbf{v}$. -/
noncomputable def mulAngle (u v : EStar3) : RStar :=
  arccosStar (innerStar u v)

theorem mulAngle_def (u v : EStar3) : mulAngle u v = arccosStar (innerStar u v) := by rfl

theorem cosStar_mulAngle {u v : EStar3}
    (hu : IsUnitStar u) (hv : IsUnitStar v) :
    cosStar (mulAngle u v) = innerStar u v := by
  rw [isUnitStar_iff_norm_toEuclidean] at hu hv
  apply logStar_injective
  simp only [mulAngle, logStar_cosStar, logStar_arccosStar, logStar_innerStar_eq_inner]
  refine Real.cos_arccos ?_ ?_
  · have h := abs_real_inner_le_norm (toEuclidean u) (toEuclidean v)
    rw [hu, hv, mul_one, abs_le] at h
    exact h.1
  · have h := abs_real_inner_le_norm (toEuclidean u) (toEuclidean v)
    rw [hu, hv, mul_one, abs_le] at h
    exact h.2

/-- Multiplicative sphere centered at $C \in \mathbb{E}_*^3$ with radius $r \in \mathbb{R}_*$:
$\{P \in \mathbb{E}_*^3 \mid \|P -_* C\|_* = r\}$. -/
def mulSphere (c : EStar3) (r : RStar) : Set EStar3 :=
  {p | normStar (vecSubStar p c) = r}

theorem mem_mulSphere_iff (c p : EStar3) (r : RStar) :
    p ∈ mulSphere c r ↔ normStar (vecSubStar p c) = r := by rfl

theorem mem_mulSphere_iff_sq (c p : EStar3) {r : RStar} (hr : 0 ≤ logStar r) :
    p ∈ mulSphere c r ↔
      ofReal ((logStar (p 0) - logStar (c 0)) ^ 2 + (logStar (p 1) - logStar (c 1)) ^ 2 +
        (logStar (p 2) - logStar (c 2)) ^ 2) = powStar r 2 := by
  rw [mem_mulSphere_iff, ← logStar_inj, logStar_normStar, ← logStar_inj, logStar_ofReal,
    logStar_powStar, Fin.sum_univ_three]
  simp only [vecSubStar_apply, logStar_subStar]
  have hnonneg : 0 ≤ (logStar (p 0) - logStar (c 0)) ^ 2 +
      (logStar (p 1) - logStar (c 1)) ^ 2 + (logStar (p 2) - logStar (c 2)) ^ 2 := by positivity
  constructor
  · intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt hnonneg] at hsq
    exact hsq
  · intro h
    exact (Real.sqrt_eq_iff_eq_sq hnonneg hr).mpr h

/-- Multiplicative unit sphere
$\mathbb{S}_*^2 = \{P \in \mathbb{E}_*^3 \mid \|P -_* \mathbf{0}_*\|_* = 1_*\}$. -/
def MulSphere2 : Set EStar3 :=
  {p | normStar (vecSubStar p vecZeroStar) = oneStar}

theorem mem_mulSphere2_iff (p : EStar3) : p ∈ MulSphere2 ↔ normStar p = oneStar := by
  have hsub : vecSubStar p vecZeroStar = p := by
    apply logVec_injective
    simp
  simp [MulSphere2, hsub]

theorem mem_mulSphere2_iff_toEuclidean (p : EStar3) :
    p ∈ MulSphere2 ↔ toEuclidean p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_mulSphere2_iff]
  change IsUnitStar p ↔ _
  rw [isUnitStar_iff_norm_toEuclidean, Metric.mem_sphere, dist_zero_right]

theorem isUnitStar_iff_sum_sq (u : EStar3) :
    IsUnitStar u ↔ ∑ i : Fin 3, logStar (u i) ^ 2 = 1 := by
  constructor
  · intro h
    have hlog : Real.sqrt (∑ i : Fin 3, logStar (u i) ^ 2) = 1 := by
      simpa using congrArg logStar h
    have hsq := congrArg (fun x ↦ x ^ 2) hlog
    have hnonneg : 0 ≤ ∑ i : Fin 3, logStar (u i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    simpa [Real.sq_sqrt hnonneg] using hsq
  · intro h
    apply logStar_injective
    simp [h]

theorem isOrthogonalStar_iff (u v : EStar3) :
    IsOrthogonalStar u v ↔ ∑ i : Fin 3, logStar (u i) * logStar (v i) = 0 := by
  constructor
  · intro h
    simpa using congrArg logStar h
  · intro h
    apply logStar_injective
    simp [h]

theorem innerStar_crossStar_left (u v : EStar3) :
    IsOrthogonalStar (crossStar u v) u := by
  rw [isOrthogonalStar_iff]
  have h0 : logStar (crossStar u v 0) =
      logStar (u 1) * logStar (v 2) - logStar (u 2) * logStar (v 1) := by
    simpa using congrArg logStar (crossStar_coord_zero u v)
  have h1 : logStar (crossStar u v 1) =
      logStar (u 2) * logStar (v 0) - logStar (u 0) * logStar (v 2) := by
    simpa using congrArg logStar (crossStar_coord_one u v)
  have h2 : logStar (crossStar u v 2) =
      logStar (u 0) * logStar (v 1) - logStar (u 1) * logStar (v 0) := by
    simpa using congrArg logStar (crossStar_coord_two u v)
  simp only [Fin.sum_univ_three, h0, h1, h2]
  ring

theorem innerStar_crossStar_right (u v : EStar3) :
    IsOrthogonalStar (crossStar u v) v := by
  rw [isOrthogonalStar_iff]
  have h0 : logStar (crossStar u v 0) =
      logStar (u 1) * logStar (v 2) - logStar (u 2) * logStar (v 1) := by
    simpa using congrArg logStar (crossStar_coord_zero u v)
  have h1 : logStar (crossStar u v 1) =
      logStar (u 2) * logStar (v 0) - logStar (u 0) * logStar (v 2) := by
    simpa using congrArg logStar (crossStar_coord_one u v)
  have h2 : logStar (crossStar u v 2) =
      logStar (u 0) * logStar (v 1) - logStar (u 1) * logStar (v 0) := by
    simpa using congrArg logStar (crossStar_coord_two u v)
  simp only [Fin.sum_univ_three, h0, h1, h2]
  ring

theorem crossStar_eq_zeroStar_iff (u v : EStar3) :
    crossStar u v = vecZeroStar ↔
      ∃ a b : RStar, (a ≠ zeroStar ∨ b ≠ zeroStar) ∧
        vecAddStar (smulStar a u) (smulStar b v) = vecZeroStar := by
  constructor
  · intro h
    have h0 : crossProduct (logVec u) (logVec v) = 0 := by
      simpa using congrArg logVec h
    have hc0 : logVec u 1 * logVec v 2 - logVec u 2 * logVec v 1 = 0 := by
      simpa [crossProduct] using congrFun h0 0
    have hc1 : logVec u 2 * logVec v 0 - logVec u 0 * logVec v 2 = 0 := by
      simpa [crossProduct] using congrFun h0 1
    have hc2 : logVec u 0 * logVec v 1 - logVec u 1 * logVec v 0 = 0 := by
      simpa [crossProduct] using congrFun h0 2
    by_cases hu : u = vecZeroStar
    · refine ⟨oneStar, zeroStar, Or.inl ?_, ?_⟩
      · exact oneStar_ne_zeroStar
      · apply logVec_injective
        simp [hu]
    · obtain ⟨i₀, hi₀⟩ : ∃ i, logVec u i ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hu
        apply logVec_injective
        ext i
        simpa using hall i
      refine ⟨ofReal (-logVec v i₀), ofReal (logVec u i₀), Or.inr ?_, ?_⟩
      · intro h1
        apply hi₀
        simpa using congrArg logStar h1
      · apply logVec_injective
        ext i
        fin_cases i <;> fin_cases i₀ <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, logVec_vecAddStar,
            logVec_smulStar, logStar_ofReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            logVec_vecZeroStar, Pi.zero_apply] <;>
          linarith
  · rintro ⟨a, b, hab, hlin⟩
    have hlog : ∀ i : Fin 3, logStar a * logVec u i + logStar b * logVec v i = 0 := by
      intro i
      have := congrFun (congrArg logVec hlin) i
      simpa [logVec_apply] using this
    apply logVec_injective
    ext i
    have h0 := hlog 0
    have h1 := hlog 1
    have h2 := hlog 2
    rcases hab with ha | hb
    · have hla : logStar a ≠ 0 := fun h ↦ ha (logStar_eq_zero_iff.mp h)
      have hu0 : logVec u 0 = -(logStar b / logStar a) * logVec v 0 := by
        field_simp; linarith
      have hu1 : logVec u 1 = -(logStar b / logStar a) * logVec v 1 := by
        field_simp; linarith
      have hu2 : logVec u 2 = -(logStar b / logStar a) * logVec v 2 := by
        field_simp; linarith
      fin_cases i
      · simp [crossProduct, hu1, hu2]; ring
      · simp [crossProduct, hu0, hu2]; ring
      · simp [crossProduct, hu0, hu1]; ring
    · have hlb : logStar b ≠ 0 := fun h ↦ hb (logStar_eq_zero_iff.mp h)
      have hv0 : logVec v 0 = -(logStar a / logStar b) * logVec u 0 := by
        field_simp; linarith
      have hv1 : logVec v 1 = -(logStar a / logStar b) * logVec u 1 := by
        field_simp; linarith
      have hv2 : logVec v 2 = -(logStar a / logStar b) * logVec u 2 := by
        field_simp; linarith
      fin_cases i
      · simp [crossProduct, hv1, hv2]; ring
      · simp [crossProduct, hv0, hv2]; ring
      · simp [crossProduct, hv0, hv1]; ring

end EStar3

end Papers.arxiv_2403_11282
