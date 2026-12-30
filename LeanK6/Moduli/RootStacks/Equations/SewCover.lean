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

public import LeanK6.Moduli.RootStacks.Equations.SewKernel
public import LeanK6.Moduli.RootStacks.Equations.Normalize

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Grafted
variable {G' : Tree n} {T T' : Tree m}


namespace Band
variable (J : Join t s n a)


variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)

open LeanK6.Divisibility.RootAlgebra.Frame

variable {x : Frame C r R} {y : Frame D r R} {x' : Frame C' r R} {y' : Frame D' r R}
    (u : Transport (glue J x y) (glue J x' y'))


variable [NeZero r]

def cover : AdjoiningRoots.Extension r (fun _ : Unit => ratio (common_left J u) (left J)) :=
  AdjoiningRoots.Extension.singleton _ _

abbrev Over (φ : R →ₐ[ℂ] S) := {g : (cover J u).A →ₐ[ℂ] S // g.comp (cover J u).ι = φ}

def root (φ : R →ₐ[ℂ] S) (g : Over J u φ) : Choice J (pull J u φ) := by
  let c := cover J u
  refine ⟨Units.map g.val.toMonoidHom (c.root ()),?_⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,← ratio_push J u φ]
  change g.val (c.root ()) ^ r = φ (ratio (common_left J u) (left J))
  rw [← map_pow,c.power]
  exact DFunLike.congr_fun g.property _

theorem root_bijective (φ : R →ₐ[ℂ] S) : Function.Bijective (root J u φ) := by
  constructor
  · intro g h d
    apply Subtype.ext
    apply (cover J u).unique (g.property.trans h.property.symm)
    intro i
    cases i
    exact congrArg (fun w => (w.val : S)) d
  · intro w
    have p : (w.val : S) ^ r = φ (ratio (common_left J u) (left J)) := by
      have t := w.property.trans (ratio_push J u φ (left J)).symm
      rw [← Units.val_pow_eq_pow_val,t]
      rfl
    obtain ⟨g,d,h⟩ := (cover J u).lift φ (fun _ => w.val) (fun _ => p)
    exact ⟨⟨g,d⟩,Subtype.ext (Units.ext (h ()))⟩

def represents (φ : R →ₐ[ℂ] S) : Over J u φ ≃ Fiber J (pull J u φ) :=
  (Equiv.ofBijective (root J u φ) (root_bijective J u φ)).trans (splitFiber J _).symm

theorem represents_at (φ : R →ₐ[ℂ] S) (g : Over J u φ) :
    (represents J u φ g).val.1.scale (left J) = Units.map g.val.toMonoidHom ((cover J u).root ()) :=
  congrArg Subtype.val (select_fill J _ (root J u φ g))

omit [NeZero r] in
theorem pull_injective {p q : Fiber J u}
    (e : p.val.1.scale (left J) = q.val.1.scale (left J)) : p = q :=
  (splitFiber J u).injective (Subtype.ext e)

variable {A : Type} [CommRing A] [Algebra ℂ A]

theorem natural (φ : R →ₐ[ℂ] S) (ψ : S →ₐ[ℂ] A) (g : Over J u φ) :
    (represents J u (ψ.comp φ) ⟨ψ.comp g.val,by rw [AlgHom.comp_assoc,g.property]⟩).val =
      (pushFiber J (pull J u φ) ψ (represents J u φ g)).val := by
  let p := pushFiber J (pull J u φ) ψ (represents J u φ g)
  let q : Fiber J (pull J u (ψ.comp φ)) := ⟨p.val,p.property.trans (pull_comp J u φ ψ)⟩
  refine congrArg Subtype.val (pull_injective J _ (q:=q) ?_)
  rw [represents_at]
  change _ = Units.map ψ.toMonoidHom ((represents J u φ g).val.1.scale (left J))
  rw [represents_at]
  exact Units.ext rfl

theorem locally_lift :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (φ : R →ₐ[ℂ] A),
      Function.Injective φ ∧ φ.toRingHom.Finite ∧ φ.toRingHom.Etale ∧
      Nonempty (Fiber J (pull J u φ)) := by
  let c := cover J u
  exact ⟨c.A,inferInstance,inferInstance,c.ι,c.injective,c.finite,c.etale,
    ⟨represents J u c.ι ⟨AlgHom.id _ _,rfl⟩⟩⟩

end Band

end Sew

end LeanK6.Divisibility.RootAlgebra
end
