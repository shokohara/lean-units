module

public import LeanUnits.Framework.Quantities.Basic
public import LeanUnits.Framework.Units.Basic

/-! SI quantities with floating-point values. -/

@[expose] public section

namespace Units

/--
Define an SI quantity as a quantity with Float values with a defined set of units.
-/
abbrev SI (units : Unit) := Quantity units Float

end Units
