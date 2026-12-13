module
public import SzpiroKO.Archive

@[expose] public section
noncomputable section
namespace SzpiroKO
open Corollaries AbcStatement NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

def ord (v : Place F) (x : F) : ℤ := -(v.valuation F x).log

def part (v : Place F) (x : F) := max 0 (ord v x)

end SzpiroKO
