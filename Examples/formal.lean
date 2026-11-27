module

public import LeanUnits.Framework.Units.Basic
public import LeanUnits.Framework.Quantities.Lemmas
public import LeanUnits.Framework.Quantities.Scaler
public import LeanUnits.Systems.Formal
public import LeanUnits.Systems.SI.Units
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace formal
open Units Real

abbrev WithDim (units : Dimension) := Quantity units ℝ
abbrev SI (units : Units.Unit) := Quantity units ℝ

section WithDim
variable (G : WithDim (Dimension.Length ^ 3 / (Dimension.Mass * Dimension.Time ^ 2)))
variable (c : WithDim Dimension.Speed)

def kepler_third_law
    (T : WithDim Dimension.Time)
    (a : WithDim Dimension.Length)
    (M m : WithDim Dimension.Mass) : Prop :=
    T² =  (4•π^2) • ↑(a³/ (G *(M + m)))

theorem kepler_third_law_dim_check
    (T : WithDim Dimension.Time) (a : WithDim Dimension.Length) (M m : WithDim Dimension.Mass) :
    𝒟 T² = 𝒟 ((4•π^2) • (a³/ (G *(M + m))))  := by
    simp_dim
    module

theorem not_kepler_third_law_dim_check
    (T : WithDim Dimension.Time) (a : WithDim Dimension.Length) (M m : WithDim Dimension.Mass) :
    ¬ 𝒟 T = 𝒟 ((4•π^2) • (a³/ (G *(M + m))))  := by
    simp_dim
    decide +kernel

def newtons_second_law
    (F : WithDim Dimension.Force)
    (m : WithDim Dimension.Mass)
    (a : WithDim Dimension.Acceleration) : Prop :=
    F = m * a

lemma newtons_second_law_dim_check
    (F : WithDim Dimension.Force)
    (m : WithDim Dimension.Mass)
    (a : WithDim Dimension.Acceleration) :
    𝒟 F =  𝒟 (m * a) := by
    simp_dim

lemma newtons_second_law_isDimensionallyCorrect :
    Quantity.IsDimensionallyCorrect newtons_second_law := by
    funext F m a
    apply propext
    change ((Inv.inv Dimension.Force.PrimeScale) • F =
      ((Inv.inv Dimension.Mass.PrimeScale) • m) *
        ((Inv.inv Dimension.Acceleration.PrimeScale) • a)) ↔ F = m * a
    have factor : (Inv.inv Dimension.Force.PrimeScale) =
        (Inv.inv Dimension.Mass.PrimeScale) * (Inv.inv Dimension.Acceleration.PrimeScale) := by
      rw [Dimension.Force, Dimension.PrimeScale.scaler_mul, mul_inv_rev, mul_comm]
    rw [Quantity.smul_mul_smul, ← factor]
    exact smul_right_inj (inv_ne_zero Dimension.PrimeScale.scaler_ne_zero)

private theorem energy_dimension : Dimension.Energy = Dimension.Mass + 2 • Dimension.Speed := by
  simp only [Dimension.Energy, Dimension.Force, Dimension.Acceleration, Dimension.Speed,
    Dimension.mul_eq_add, Dimension.div_eq_sub, Dimension.npow_eq_nsmul]
  abel

def einstein_mass_energy_equivalence_val
    (E : WithDim Dimension.Energy)
    (m : WithDim Dimension.Mass)
    (c : WithDim Dimension.Speed) : Prop :=
  E.val = m.val * c.val ^ 2

lemma einstein_mass_energy_equivalence_isDimensionallyCorrect :
    Quantity.IsDimensionallyCorrect einstein_mass_energy_equivalence_val := by
    funext E m c
    apply propext
    change ((Inv.inv Dimension.Energy.PrimeScale) * E.val =
      ((Inv.inv Dimension.Mass.PrimeScale) * m.val) *
        ((Inv.inv Dimension.Speed.PrimeScale) * c.val) ^ 2) ↔ E.val = m.val * c.val ^ 2
    have scaled : ((Inv.inv Dimension.Mass.PrimeScale) * m.val) *
        ((Inv.inv Dimension.Speed.PrimeScale) * c.val) ^ 2 =
        (Inv.inv Dimension.Energy.PrimeScale) * (m.val * c.val ^ 2) := by
      rw [energy_dimension, Dimension.PrimeScale.scaler_add, Dimension.PrimeScale.scaler_nsmul,
        mul_inv_rev, ← inv_pow]
      ring
    rw [scaled]
    exact mul_right_inj' (inv_ne_zero Dimension.PrimeScale.scaler_ne_zero)

def einstein_mass_energy_equivalence
    (E : WithDim Dimension.Energy)
    (m : WithDim Dimension.Mass)
    (c : WithDim Dimension.Speed) : Prop :=
    E =  ↑(m * c²)

lemma einstein_mass_energy_equivalence_dim_check
    (E : WithDim Dimension.Energy)
    (m : WithDim Dimension.Mass)
    (c : WithDim Dimension.Speed) :
    𝒟 E = 𝒟 (m * c²) := by
    simp_dim
    module

theorem not_e_equal_mc_dim_check (E : WithDim Dimension.Energy) (m : WithDim Dimension.Mass) :
   ¬ 𝒟 E =  𝒟 (m * c) := by
    simp_dim
    decide +kernel

end WithDim

section SI

variable (G : SI (Unit.meter ^ 3 / (Unit.kilogram * Unit.second ^ 2)))
variable (c : SI (Unit.meter / Unit.second))

theorem kepler_third_law_unit_check
    (T : SI Unit.second) (a : SI Unit.meter) (M m : SI Unit.kilogram) :
    𝒟 T² = 𝒟 ((4•π^2) • (a³/ (G *(M + m))))  := by
    simp_dim
    module

end SI

end formal
