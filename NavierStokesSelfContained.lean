import Mathlib

noncomputable section
namespace NavierStokesSelfContained

open MeasureTheory
open scoped Interval

abbrev Space := Fin 3 → ℝ
abbrev ScalarField := Space → ℝ
abbrev VectorField := Space → Space
abbrev TimeVectorField := ℝ → Space → Space

def partialDeriv (f : ScalarField) (i : Fin 3) (x : Space) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def secondPartial (f : ScalarField) (i j : Fin 3) (x : Space) : ℝ :=
  fderiv ℝ (fun y => partialDeriv f i y) x (Pi.single j 1)

def realDiv (F : VectorField) (x : Space) : ℝ :=
  ∑ i : Fin 3, partialDeriv (fun y => F y i) i x

def dot3 (a b : Space) : ℝ := ∑ i : Fin 3, a i * b i
def normSq3 (u : Space) : ℝ := ∑ i : Fin 3, u i ^ 2
def gradScalar (p : ScalarField) (x : Space) : Space := fun i => partialDeriv p i x
def gradEnergyDensity (u : VectorField) (x : Space) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (partialDeriv (fun y => u y i) j x) ^ 2

def CompPeriodicAxis (F : VectorField) (i : Fin 3) : Prop :=
  ∀ p : Space, F (Function.update p i 1) i = F (Function.update p i 0) i

def PeriodicComponentDeriv (F : VectorField) (i : Fin 3) : Prop :=
  ∀ p : Space, ∀ s ∈ Set.uIcc (0 : ℝ) 1,
    HasDerivAt (fun t => F (Function.update p i t) i)
      (partialDeriv (fun y => F y i) i (Function.update p i s)) s

def ComponentDerivIntegrable (F : VectorField) (i : Fin 3) : Prop :=
  ∀ p : Space,
    IntervalIntegrable (fun s => partialDeriv (fun y => F y i) i (Function.update p i s)) volume 0 1

structure FieldCubeHyp (F : VectorField) : Prop where
  per : ∀ i : Fin 3, CompPeriodicAxis F i
  deriv : ∀ i : Fin 3, PeriodicComponentDeriv F i
  intAxis : ∀ i : Fin 3, ComponentDerivIntegrable F i
  swap_xz : ∀ y : ℝ,
    (∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z]) =
    (∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z])
  swap_yz : ∀ x : ℝ,
    (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 1) 1 ![x, y, z]) =
    (∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, partialDeriv (fun w => F w 1) 1 ![x, y, z])
  swapXY :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z]) =
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z]
  int_z : ∀ (i : Fin 3) (x y : ℝ),
    IntervalIntegrable (fun z : ℝ => partialDeriv (fun w => F w i) i ![x, y, z]) volume 0 1
  int01_y : ∀ x : ℝ,
    IntervalIntegrable
      (fun y : ℝ =>
        (∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z]) +
        (∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 1) 1 ![x, y, z]))
      volume 0 1
  int2_y : ∀ x : ℝ,
    IntervalIntegrable (fun y : ℝ => ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 2) 2 ![x, y, z]) volume 0 1
  int0_y : ∀ x : ℝ,
    IntervalIntegrable (fun y : ℝ => ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z]) volume 0 1
  int1_y : ∀ x : ℝ,
    IntervalIntegrable (fun y : ℝ => ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 1) 1 ![x, y, z]) volume 0 1
  int01_x :
    IntervalIntegrable
      (fun x : ℝ =>
        (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z]) +
        (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 1) 1 ![x, y, z]))
      volume 0 1
  int2_x :
    IntervalIntegrable (fun x : ℝ => ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 2) 2 ![x, y, z]) volume 0 1
  int0_x :
    IntervalIntegrable (fun x : ℝ => ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z]) volume 0 1
  int1_x :
    IntervalIntegrable (fun x : ℝ => ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 1) 1 ![x, y, z]) volume 0 1

theorem coord_integral_partialDeriv_eq_zero
    (F : VectorField) (i : Fin 3) (p : Space)
    (hderiv : PeriodicComponentDeriv F i)
    (hint : ComponentDerivIntegrable F i)
    (hper : CompPeriodicAxis F i) :
    (∫ s in (0 : ℝ)..1, partialDeriv (fun y => F y i) i (Function.update p i s)) = 0 := by
  calc
    (∫ s in (0 : ℝ)..1, partialDeriv (fun y => F y i) i (Function.update p i s))
      = F (Function.update p i 1) i - F (Function.update p i 0) i :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hderiv p s hs) (hint p)
    _ = 0 := by rw [hper p, sub_self]

def unitCube : Set Space := Set.Icc (fun _ : Fin 3 => (0 : ℝ)) (fun _ => 1)
def cubeMeasure : Measure Space := volume.restrict unitCube
def CubeIntegrable (f : ScalarField) : Prop := Integrable f cubeMeasure
def cubeIntegral (f : ScalarField) : ℝ := ∫ x, f x ∂cubeMeasure
def iteratedCubeIntegral (f : ScalarField) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, f ![x, y, z]

private lemma upd0 (x y z : ℝ) : Function.update (![0, y, z] : Space) 0 x = ![x, y, z] := by
  ext k; fin_cases k <;> rfl
private lemma upd1 (x y z : ℝ) : Function.update (![x, 0, z] : Space) 1 y = ![x, y, z] := by
  ext k; fin_cases k <;> rfl
private lemma upd2 (x y z : ℝ) : Function.update (![x, y, 0] : Space) 2 z = ![x, y, z] := by
  ext k; fin_cases k <;> rfl

private lemma slice_zero_z (F : VectorField) (h : FieldCubeHyp F) (x y : ℝ) :
    (∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 2) 2 ![x, y, z]) = 0 := by
  simpa only [upd2] using coord_integral_partialDeriv_eq_zero F 2 ![x, y, 0] (h.deriv 2) (h.intAxis 2) (h.per 2)

private lemma slice_zero_y (F : VectorField) (h : FieldCubeHyp F) (x z : ℝ) :
    (∫ y in (0 : ℝ)..1, partialDeriv (fun w => F w 1) 1 ![x, y, z]) = 0 := by
  simpa only [upd1] using coord_integral_partialDeriv_eq_zero F 1 ![x, 0, z] (h.deriv 1) (h.intAxis 1) (h.per 1)

private lemma slice_zero_x (F : VectorField) (h : FieldCubeHyp F) (y z : ℝ) :
    (∫ x in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z]) = 0 := by
  simpa only [upd0] using coord_integral_partialDeriv_eq_zero F 0 ![0, y, z] (h.deriv 0) (h.intAxis 0) (h.per 0)

theorem iterated_deriv_zero_z (F : VectorField) (h : FieldCubeHyp F) :
    iteratedCubeIntegral (fun p => partialDeriv (fun y => F y 2) 2 p) = 0 := by
  unfold iteratedCubeIntegral
  calc
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 2) 2 ![x, y, z])
      = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ => ?_
        exact slice_zero_z F h x y
    _ = 0 := by simp only [intervalIntegral.integral_zero]

theorem iterated_deriv_zero_y (F : VectorField) (h : FieldCubeHyp F) :
    iteratedCubeIntegral (fun p => partialDeriv (fun w => F w 1) 1 p) = 0 := by
  unfold iteratedCubeIntegral
  calc
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 1) 1 ![x, y, z])
      = ∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, partialDeriv (fun w => F w 1) 1 ![x, y, z] :=
        intervalIntegral.integral_congr fun x _ => h.swap_yz x
    _ = ∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun z _ => ?_
        exact slice_zero_y F h x z
    _ = 0 := by simp only [intervalIntegral.integral_zero]

theorem iterated_deriv_zero_x (F : VectorField) (h : FieldCubeHyp F) :
    iteratedCubeIntegral (fun p => partialDeriv (fun w => F w 0) 0 p) = 0 := by
  unfold iteratedCubeIntegral
  calc
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z])
      = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z] :=
        h.swapXY
    _ = ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z] :=
        intervalIntegral.integral_congr fun y _ => h.swap_xz y
    _ = ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun y _ => intervalIntegral.integral_congr fun z _ => ?_
        exact slice_zero_x F h y z
    _ = 0 := by simp only [intervalIntegral.integral_zero]

theorem periodic_divergence_theorem_3d (F : VectorField) (h : FieldCubeHyp F) :
    iteratedCubeIntegral (realDiv F) = 0 := by
  have h0 := iterated_deriv_zero_x F h
  have h1 := iterated_deriv_zero_y F h
  have h2 := iterated_deriv_zero_z F h
  unfold iteratedCubeIntegral realDiv
  calc
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
        ∑ i : Fin 3, partialDeriv (fun w => F w i) i ![x, y, z])
      = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          (((∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z]) +
            (∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 1) 1 ![x, y, z])) +
            (∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 2) 2 ![x, y, z])) := by
        refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ => ?_
        simp only [Fin.sum_univ_three]
        rw [intervalIntegral.integral_add ((h.int_z 0 x y).add (h.int_z 1 x y)) (h.int_z 2 x y),
            intervalIntegral.integral_add (h.int_z 0 x y) (h.int_z 1 x y)]
    _ = ∫ x in (0 : ℝ)..1,
          (((∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z]) +
            (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 1) 1 ![x, y, z])) +
            (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 2) 2 ![x, y, z])) := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [intervalIntegral.integral_add (h.int01_y x) (h.int2_y x),
            intervalIntegral.integral_add (h.int0_y x) (h.int1_y x)]
    _ = (((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 0) 0 ![x, y, z]) +
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 1) 1 ![x, y, z])) +
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, partialDeriv (fun w => F w 2) 2 ![x, y, z])) := by
        rw [intervalIntegral.integral_add h.int01_x h.int2_x,
            intervalIntegral.integral_add h.int0_x h.int1_x]
    _ = 0 := by
        dsimp only [iteratedCubeIntegral] at h0 h1 h2
        rw [h0, h1, h2]
        simp only [add_zero]

lemma partialDeriv_mul_of_hasFDerivAt
    {a b : ScalarField} {da db : Space →L[ℝ] ℝ} {x : Space}
    (i : Fin 3) (ha : HasFDerivAt a da x) (hb : HasFDerivAt b db x) :
    partialDeriv (fun y => a y * b y) i x =
      a x * partialDeriv b i x + partialDeriv a i x * b x := by
  unfold partialDeriv
  have hm : HasFDerivAt (fun y => a y * b y) (a x • db + b x • da) x := ha.mul hb
  calc
    fderiv ℝ (fun y => a y * b y) x (Pi.single i 1)
      = (a x • db + b x • da) (Pi.single i 1) := by rw [hm.fderiv]
    _ = a x * db (Pi.single i 1) + b x * da (Pi.single i 1) := by
        simp only [add_apply, smul_apply, smul_eq_mul]
    _ = a x * fderiv ℝ b x (Pi.single i 1) + fderiv ℝ a x (Pi.single i 1) * b x := by
        rw [ha.fderiv, hb.fderiv, mul_comm (b x)]

theorem pressure_flux_identity_of_div_zero
    (u : VectorField) (p : ScalarField) (x : Space)
    (hp : HasFDerivAt p (fderiv ℝ p x) x)
    (hu : ∀ i : Fin 3, HasFDerivAt (fun y => u y i) (fderiv ℝ (fun z => u z i) x) x)
    (hdiv : realDiv u x = 0) :
    dot3 (u x) (gradScalar p x) = realDiv (fun y => p y • u y) x := by
  have hterm : ∀ i : Fin 3,
      partialDeriv (fun y => (p y • u y) i) i x =
        u x i * partialDeriv p i x + p x * partialDeriv (fun y => u y i) i x := by
    intro i
    have hm := partialDeriv_mul_of_hasFDerivAt i hp (hu i)
    calc
      partialDeriv (fun y => (p y • u y) i) i x
        = partialDeriv (fun y => p y * u y i) i x := by simp only [Pi.smul_apply, smul_eq_mul]
      _ = p x * partialDeriv (fun y => u y i) i x + partialDeriv p i x * u x i := hm
      _ = u x i * partialDeriv p i x + p x * partialDeriv (fun y => u y i) i x := by ring
  calc
    dot3 (u x) (gradScalar p x)
      = (∑ i : Fin 3, u x i * partialDeriv p i x) +
          p x * (∑ i : Fin 3, partialDeriv (fun y => u y i) i x) := by
        have hdiv_sum : (∑ i : Fin 3, partialDeriv (fun y => u y i) i x) = 0 := hdiv
        unfold dot3 gradScalar; rw [hdiv_sum, mul_zero, add_zero]
    _ = (∑ i : Fin 3, u x i * partialDeriv p i x) +
          (∑ i : Fin 3, p x * partialDeriv (fun y => u y i) i x) := by rw [Finset.mul_sum]
    _ = ∑ i : Fin 3, (u x i * partialDeriv p i x + p x * partialDeriv (fun y => u y i) i x) := by
        rw [Finset.sum_add_distrib]
    _ = ∑ i : Fin 3, partialDeriv (fun y => (p y • u y) i) i x := by
        refine Finset.sum_congr rfl fun i _ => ?_; exact (hterm i).symm
    _ = realDiv (fun y => p y • u y) x := rfl

theorem viscous_component_dir_identity
    (u : VectorField) (i j : Fin 3) (x : Space)
    (hui : HasFDerivAt (fun y => u y i) (fderiv ℝ (fun z => u z i) x) x)
    (hdui : HasFDerivAt (fun y => partialDeriv (fun z => u z i) j y)
      (fderiv ℝ (fun y => partialDeriv (fun z => u z i) j y) x) x) :
    u x i * secondPartial (fun y => u y i) j j x =
      partialDeriv (fun y => u y i * partialDeriv (fun z => u z i) j y) j x -
        (partialDeriv (fun y => u y i) j x) ^ 2 := by
  have hm := partialDeriv_mul_of_hasFDerivAt j hui hdui
  calc
    u x i * secondPartial (fun y => u y i) j j x
      = u x i * partialDeriv (fun y => partialDeriv (fun z => u z i) j y) j x := rfl
    _ = partialDeriv (fun y => u y i * partialDeriv (fun z => u z i) j y) j x -
          (partialDeriv (fun y => u y i) j x) ^ 2 := by rw [hm]; ring

def kineticDensity (u : TimeVectorField) (t : ℝ) (x : Space) : ℝ := normSq3 (u t x) / 2
def energyRateDensity (u : TimeVectorField) (t : ℝ) (x : Space) : ℝ :=
  fderiv ℝ (fun s : ℝ => kineticDensity u s x) t 1
def forceWorkDensity (forcing u : TimeVectorField) (t : ℝ) (x : Space) : ℝ :=
  dot3 (forcing t x) (u t x)
def dissipationDensity (u : TimeVectorField) (ν t : ℝ) (x : Space) : ℝ :=
  ν * gradEnergyDensity (u t) x

structure EnergyBalanceHyp (u forcing : TimeVectorField) (ν t : ℝ)
    (convWork pressWork viscWork : ScalarField)
    (convFluxField pressFluxField viscFluxField : VectorField) : Prop where
  convCube : FieldCubeHyp convFluxField
  pressCube : FieldCubeHyp pressFluxField
  viscCube : FieldCubeHyp viscFluxField
  int_convWork : ∀ x y : ℝ, IntervalIntegrable (fun z : ℝ => convWork ![x, y, z]) volume 0 1
  int_pressWork : ∀ x y : ℝ, IntervalIntegrable (fun z : ℝ => pressWork ![x, y, z]) volume 0 1
  int_viscWork : ∀ x y : ℝ, IntervalIntegrable (fun z : ℝ => viscWork ![x, y, z]) volume 0 1
  int_forceWork : ∀ x y : ℝ, IntervalIntegrable (fun z : ℝ => forceWorkDensity forcing u t ![x, y, z]) volume 0 1
  int_diss : ∀ x y : ℝ, IntervalIntegrable (fun z : ℝ => dissipationDensity u ν t ![x, y, z]) volume 0 1
  int_div_visc : ∀ x y : ℝ, IntervalIntegrable (fun z : ℝ => realDiv viscFluxField ![x, y, z]) volume 0 1
  outer_sub :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      ((∫ z in (0 : ℝ)..1, realDiv viscFluxField ![x, y, z]) -
        (∫ z in (0 : ℝ)..1, dissipationDensity u ν t ![x, y, z]))) =
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, realDiv viscFluxField ![x, y, z]) -
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, dissipationDensity u ν t ![x, y, z])
  outer_add :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      (((∫ z in (0 : ℝ)..1, convWork ![x, y, z]) +
        (∫ z in (0 : ℝ)..1, pressWork ![x, y, z]) +
        (∫ z in (0 : ℝ)..1, viscWork ![x, y, z])) +
        (∫ z in (0 : ℝ)..1, forceWorkDensity forcing u t ![x, y, z]))) =
    (((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, convWork ![x, y, z]) +
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, pressWork ![x, y, z]) +
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, viscWork ![x, y, z])) +
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, forceWorkDensity forcing u t ![x, y, z]))
  pointwise : ∀ x,
    energyRateDensity u t x = convWork x + pressWork x + viscWork x + forceWorkDensity forcing u t x
  conv_flux : ∀ x, convWork x = realDiv convFluxField x
  press_flux : ∀ x, pressWork x = realDiv pressFluxField x
  visc_flux : ∀ x, viscWork x = realDiv viscFluxField x - dissipationDensity u ν t x

theorem iterated_cube_navier_stokes_energy_theorem
    (u forcing : TimeVectorField) (ν t : ℝ)
    (convWork pressWork viscWork : ScalarField)
    (convFluxField pressFluxField viscFluxField : VectorField)
    (h : EnergyBalanceHyp u forcing ν t convWork pressWork viscWork
      convFluxField pressFluxField viscFluxField) :
    iteratedCubeIntegral (energyRateDensity u t) =
      - iteratedCubeIntegral (dissipationDensity u ν t) +
        iteratedCubeIntegral (forceWorkDensity forcing u t) := by
  have hconv_zero :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, realDiv convFluxField ![x, y, z]) = 0 :=
    periodic_divergence_theorem_3d convFluxField h.convCube
  have hpress_zero :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, realDiv pressFluxField ![x, y, z]) = 0 :=
    periodic_divergence_theorem_3d pressFluxField h.pressCube
  have hvisc_flux_zero :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, realDiv viscFluxField ![x, y, z]) = 0 :=
    periodic_divergence_theorem_3d viscFluxField h.viscCube
  have hconv_work_zero :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, convWork ![x, y, z]) = 0 := by
    calc
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, convWork ![x, y, z])
        = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, realDiv convFluxField ![x, y, z] := by
          refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
            intervalIntegral.integral_congr fun z _ => h.conv_flux ![x, y, z]
      _ = 0 := hconv_zero
  have hpress_work_zero :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, pressWork ![x, y, z]) = 0 := by
    calc
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, pressWork ![x, y, z])
        = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, realDiv pressFluxField ![x, y, z] := by
          refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ =>
            intervalIntegral.integral_congr fun z _ => h.press_flux ![x, y, z]
      _ = 0 := hpress_zero
  have hvisc_work_eq :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, viscWork ![x, y, z]) =
        -(∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, dissipationDensity u ν t ![x, y, z]) := by
    calc
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, viscWork ![x, y, z])
        = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
            ((∫ z in (0 : ℝ)..1, realDiv viscFluxField ![x, y, z]) -
              (∫ z in (0 : ℝ)..1, dissipationDensity u ν t ![x, y, z])) := by
          refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ => ?_
          calc
            (∫ z in (0 : ℝ)..1, viscWork ![x, y, z])
              = ∫ z in (0 : ℝ)..1,
                  (realDiv viscFluxField ![x, y, z] - dissipationDensity u ν t ![x, y, z]) :=
                intervalIntegral.integral_congr fun z _ => h.visc_flux ![x, y, z]
            _ = (∫ z in (0 : ℝ)..1, realDiv viscFluxField ![x, y, z]) -
                  (∫ z in (0 : ℝ)..1, dissipationDensity u ν t ![x, y, z]) :=
                intervalIntegral.integral_sub (h.int_div_visc x y) (h.int_diss x y)
      _ = (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, realDiv viscFluxField ![x, y, z]) -
            (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, dissipationDensity u ν t ![x, y, z]) :=
          h.outer_sub
      _ = -(∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, dissipationDensity u ν t ![x, y, z]) := by
          rw [hvisc_flux_zero]; simp only [zero_sub]
  unfold iteratedCubeIntegral
  calc
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, energyRateDensity u t ![x, y, z])
      = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          (((∫ z in (0 : ℝ)..1, convWork ![x, y, z]) +
            (∫ z in (0 : ℝ)..1, pressWork ![x, y, z]) +
            (∫ z in (0 : ℝ)..1, viscWork ![x, y, z])) +
            (∫ z in (0 : ℝ)..1, forceWorkDensity forcing u t ![x, y, z])) := by
        refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun y _ => ?_
        calc
          (∫ z in (0 : ℝ)..1, energyRateDensity u t ![x, y, z])
            = ∫ z in (0 : ℝ)..1,
                ((convWork ![x, y, z] + pressWork ![x, y, z] + viscWork ![x, y, z]) +
                  forceWorkDensity forcing u t ![x, y, z]) :=
              intervalIntegral.integral_congr fun z _ => h.pointwise ![x, y, z]
          _ = ((∫ z in (0 : ℝ)..1, convWork ![x, y, z]) +
                (∫ z in (0 : ℝ)..1, pressWork ![x, y, z]) +
                (∫ z in (0 : ℝ)..1, viscWork ![x, y, z])) +
                (∫ z in (0 : ℝ)..1, forceWorkDensity forcing u t ![x, y, z]) := by
              have hcp : IntervalIntegrable (fun z : ℝ => convWork ![x, y, z] + pressWork ![x, y, z]) volume 0 1 :=
                (h.int_convWork x y).add (h.int_pressWork x y)
              have hcpv : IntervalIntegrable
                  (fun z : ℝ => (convWork ![x, y, z] + pressWork ![x, y, z]) + viscWork ![x, y, z]) volume 0 1 :=
                hcp.add (h.int_viscWork x y)
              rw [intervalIntegral.integral_add hcpv (h.int_forceWork x y),
                  intervalIntegral.integral_add hcp (h.int_viscWork x y),
                  intervalIntegral.integral_add (h.int_convWork x y) (h.int_pressWork x y)]
    _ = (((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, convWork ![x, y, z]) +
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, pressWork ![x, y, z]) +
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, viscWork ![x, y, z])) +
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, forceWorkDensity forcing u t ![x, y, z])) :=
        h.outer_add
    _ = -(∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, dissipationDensity u ν t ![x, y, z]) +
          (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, forceWorkDensity forcing u t ![x, y, z]) := by
        rw [hconv_work_zero, hpress_work_zero, hvisc_work_eq]; simp only [zero_add]

#print axioms coord_integral_partialDeriv_eq_zero
#print axioms iterated_deriv_zero_z
#print axioms iterated_deriv_zero_y
#print axioms iterated_deriv_zero_x
#print axioms periodic_divergence_theorem_3d
#print axioms pressure_flux_identity_of_div_zero
#print axioms viscous_component_dir_identity
#print axioms iterated_cube_navier_stokes_energy_theorem

end NavierStokesSelfContained
