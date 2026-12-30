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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.Link

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootComparison
open CategoryTheory LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical

variable {A B : Orbifold.Atlas} {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W]

namespace Span
variable (P : Span A B)

def sectionAt (a b : A.Obj) : P.X :=
  if b ∈ P.left.U a then P.left.s a b else P.left.choose b

theorem sectionAt_base (a b : A.Obj) : P.base (P.sectionAt a b) = b := by
  unfold sectionAt
  split
  · exact P.left.proj _ _ ‹_›
  exact P.left.apply b

theorem sectionAt_near (a : A.Obj) : Near (P.sectionAt a) a := by
  have h : P.left.U a ∈ 𝓝 a := (P.left.op a).mem_nhds (P.left.mem a)
  exact Near.congr (f:=P.left.s a) ⟨_,h,P.left.cont a⟩
    (Filter.Eventually.mono h fun _ e => (ite_eq_left e).symm)

def lift (F : Family A Y) : P.Lift F where
  obj t := P.over (P.left.choose (F.obj t))
  base i t := P.over (P.sectionAt (F.chart i i).base (F.chart i t).base)
  value t := ⟨_,P.left.apply (F.obj t),rfl⟩
  localValue i t := ⟨_,P.sectionAt_base (F.chart i i).base (F.chart i t).base,rfl⟩
  cont i := (P.sectionAt_near _).comp (F.near_chart i)

variable [Regular A] [Regular B]

def send (Y : Type) [TopologicalSpace Y] : Family A Y ⥤ Family B Y where
  obj F := (P.lift F).family
  map {F G} p := (P.lift F).link.map (P.lift G).link p
  map_id F := (P.lift F).link.map_id
  map_comp {F G H} p q := (P.lift F).link.map_comp (P.lift G).link (P.lift H).link p q

theorem pull_send (q : C(Z,Y)) :
    Family.pull A q ⋙ P.send Z = P.send Y ⋙ Family.pull B q := rfl

def fullyFaithful (Y : Type) [TopologicalSpace Y] : (P.send Y).FullyFaithful where
  preimage {F G} p := ((P.lift F).link.homEquiv (P.lift G).link).symm p
  map_preimage {F G} p := ((P.lift F).link.homEquiv (P.lift G).link).apply_symm_apply p
  preimage_map {F G} p := ((P.lift F).link.homEquiv (P.lift G).link).symm_apply_apply p

def compare {F : Family A Y} {G : Family B Y} (L : P.Link F G) :
    (P.send Y).obj F ≅ G :=
  asIso ((P.lift F).link.map L (𝟙 F))

theorem compare_naturality {F F' : Family A Y} {G G' : Family B Y}
    (L : P.Link F G) (M : P.Link F' G') (p : F ⟶ F') :
    (P.send Y).map p ≫ (P.compare M).hom = (P.compare L).hom ≫ L.map M p := by
  change ((P.lift F).link.map (P.lift F').link p) ≫ (P.lift F').link.map M (𝟙 _) =
    (P.lift F).link.map L (𝟙 _) ≫ L.map M p
  rw [← Link.map_comp,← Link.map_comp,Category.id_comp,Category.comp_id]

def counit (Y : Type) [TopologicalSpace Y] : P.symm.send Y ⋙ P.send Y ≅ 𝟭 (Family B Y) :=
  NatIso.ofComponents (fun G => P.compare (P.symm.lift G).link.symm)
    (fun {G H} p => by
      refine (P.compare_naturality (P.symm.lift G).link.symm
        (P.symm.lift H).link.symm ((P.symm.send Y).map p)).trans ?_
      exact congrArg ((P.compare (P.symm.lift G).link.symm).hom ≫ ·)
        (((P.symm.lift G).link.homEquiv (P.symm.lift H).link).symm_apply_apply p))

instance isEquivalence (Y : Type) [TopologicalSpace Y] : (P.send Y).IsEquivalence where
  faithful := (P.fullyFaithful Y).faithful
  full := (P.fullyFaithful Y).full
  essSurj := ⟨fun G => ⟨_,⟨(P.counit Y).app G⟩⟩⟩

def equivalence (Y : Type) [TopologicalSpace Y] : Family A Y ≌ Family B Y :=
  (P.send Y).asEquivalence

theorem pulls (q : C(Z,Y)) :
    Family.pull A q ⋙ (P.equivalence Z).functor =
      (P.equivalence Y).functor ⋙ Family.pull B q := P.pull_send q

end Span

end LeanK6.Divisibility.RootComparison
end
