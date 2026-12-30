/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Moduli.Stacks.FiniteDescent.Monodromy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.FiniteDescent
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 960000
variable {A B C : Orbifold.Atlas} {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}

variable {X : Type} [Groupoid.{0} X] {S : Test X}

inductive Matched (S : Test X) : ∀ {a b c d : Point S.model}, (a ⟶ b) → (c ⟶ d) →
    (S.map.obj a ⟶ S.map.obj c) → (S.map.obj b ⟶ S.map.obj d) → Prop
  | basic {a b c d : Point S.model} {p : a ⟶ b} {q : c ⟶ d}
      {l : S.map.obj a ⟶ S.map.obj c} {r : S.map.obj b ⟶ S.map.obj d}
      (k : l ≫ S.map.map q = S.map.map p ≫ r)
      (hp : Point.finish p = a.lift) (hq : Point.finish q = c.lift) : Matched S p q l r
  | move {a b c d : Point S.model} {p : a ⟶ b} {q : c ⟶ d} (l : a ⟶ c) (r : b ⟶ d)
      (k : l ≫ q = p ≫ r) (hl : Point.finish l = a.lift) (hr : Point.finish r = b.lift) :
      Matched S p q (S.map.map l) (S.map.map r)
  | probe {M : Cover} (t : Model M) (f g : Cover.Map M S.model)
      (hf : t.K.Hol S.metric.K f.map) (hg : t.K.Hol S.metric.K g.map)
      (α : Point.map f ⋙ S.map ⟶ Point.map g ⋙ S.map) {a b : Point M} (w : a ⟶ b) :
      Matched S ((Point.map f).map w) ((Point.map g).map w) (α.app a) (α.app b)
  | comp {a b c d e f : Point S.model} {p : a ⟶ b} {q : b ⟶ c} {u : d ⟶ e} {v : e ⟶ f}
      {l : S.map.obj a ⟶ S.map.obj d} {m : S.map.obj b ⟶ S.map.obj e}
      {r : S.map.obj c ⟶ S.map.obj f} (h : Matched S p u l m) (k : Matched S q v m r) :
      Matched S (p ≫ q) (u ≫ v) l r

namespace Matched

variable {a b c d : Point S.model} {p : a ⟶ b} {q : c ⟶ d}
    {l : S.map.obj a ⟶ S.map.obj c} {r : S.map.obj b ⟶ S.map.obj d}
    (h : Matched S p q l r)

include h in
theorem square : l ≫ S.map.map q = S.map.map p ≫ r := by
  induction h with
  | basic k _ _ => exact k
  | move _ _ k _ _ => rw [← S.map.map_comp,k,S.map.map_comp]
  | probe _ _ _ _ _ α w => exact (α.naturality w).symm
  | comp _ _ h k => rw [S.map.map_comp,S.map.map_comp,← Category.assoc,h,Category.assoc,k,
      Category.assoc]

end Matched

end LeanK6.Divisibility.FiniteDescent
end

