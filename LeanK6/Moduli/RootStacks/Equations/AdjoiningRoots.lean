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

public import LeanK6.Moduli.RootStacks.Equations.EtaleRootAdjunction
public import Mathlib.Data.Fintype.Option

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Polynomial
open scoped Classical

namespace AdjoiningRoots

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]


variable {I J : Type} {r : ℕ}

structure Extension (r : ℕ) (u : I → Rˣ) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra ℂ A]
  ι : R →ₐ[ℂ] A
  root : I → Aˣ
  power : ∀ i, (root i : A) ^ r = ι (u i)
  etale : ι.toRingHom.Etale
  finite : ι.toRingHom.Finite
  injective : Function.Injective ι
  lift : ∀ {S : Type} [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S) (v : I → Sˣ),
    (∀ i, (v i : S) ^ r = f (u i)) →
      ∃ g : A →ₐ[ℂ] S, g.comp ι = f ∧ ∀ i, g (root i) = v i
  unique : ∀ {S : Type} [CommRing S] [Algebra ℂ S] {f g : A →ₐ[ℂ] S},
    f.comp ι = g.comp ι → (∀ i, f (root i) = g (root i)) → f = g

attribute [instance] Extension.ring Extension.alg

namespace Extension

def singleton (r : ℕ) [NeZero r] (a : Rˣ) :
    Extension r (fun _ : Unit => a) where
  A := Step r a
  ι := stepMap r a
  root _ := stepRoot r a
  power _ := step_power r a
  etale := step_etale r a
  finite := step_finite r a
  injective := step_injective r a
  lift f v h := by
    obtain ⟨g,e,p⟩ := step_universal r a f (v ()) (h ())
    exact ⟨g,e,fun _ => p⟩
  unique e h := step_ext r a e (h ())

def empty (r : ℕ) (u : PEmpty → Rˣ) : Extension r u where
  A := R
  ι := AlgHom.id ℂ R
  root := PEmpty.elim
  power i := i.elim
  etale := RingHom.Etale.of_bijective Function.bijective_id
  finite := RingHom.Finite.of_surjective _ Function.surjective_id
  injective := Function.injective_id
  lift f _ _ := ⟨f,rfl,fun i => i.elim⟩
  unique e _ := e

def reindex (e : I ≃ J) (u : J → Rˣ) (B : Extension r (u ∘ e)) : Extension r u where
  A := B.A
  ι := B.ι
  root j := B.root (e.symm j)
  power j := by rw [B.power,Function.comp_apply,e.apply_symm_apply]
  etale := B.etale
  finite := B.finite
  injective := B.injective
  lift f v h := by
    obtain ⟨g,a,b⟩ := B.lift f (v ∘ e) (fun i => h (e i))
    exact ⟨g,a,fun j => by rw [b,Function.comp_apply,e.apply_symm_apply]⟩
  unique h k := B.unique h (fun i => by simpa only [e.symm_apply_apply] using k (e i))

def adjoin (u : Option I → Rˣ) (B : Extension r (u ∘ some))
    (D : Extension r (fun _ : Unit => Units.map B.ι.toMonoidHom (u none))) :
    Extension r u where
  A := D.A
  ι := D.ι.comp B.ι
  root i := i.elim (D.root ()) (fun j => Units.map D.ι.toMonoidHom (B.root j))
  power i := by
    rcases i with _|j
    · exact D.power ()
    change (D.ι (B.root j) : D.A) ^ r = D.ι (B.ι (u (some j)))
    rw [← map_pow,B.power]; rfl
  etale := RingHom.Etale.stableUnderComposition _ _ B.etale D.etale
  finite := D.finite.comp B.finite
  injective := D.injective.comp B.injective
  lift f v h := by
    obtain ⟨g,eg,k⟩ := B.lift f (v ∘ some) (fun i => h (some i))
    have p : (v none : _) ^ r = g (B.ι (u none)) := by rw [h,← eg]; rfl
    obtain ⟨l,el,o⟩ := D.lift g (fun _ => v none) (fun _ => p)
    refine ⟨l,?_,?_⟩
    · exact (congrArg (fun t => AlgHom.comp t B.ι) el).trans eg
    · rintro (_|i)
      · exact o ()
      · exact (DFunLike.congr_fun el (B.root i : B.A)).trans (k i)
  unique := by
    intro S _ _ f g h k
    apply D.unique
    · exact B.unique h (fun i => k (some i))
    · exact fun _ => k none

theorem exists_extension (r : ℕ) [NeZero r] [Finite I] (u : I → Rˣ) :
    Nonempty (Extension r u) := by
  let P (J : Type) := ∀ v : J → Rˣ, Nonempty (Extension r v)
  suffices h : P I from h u
  apply Finite.induction_empty_option (P := P)
  · intro A B e ih v
    obtain ⟨D⟩ := ih (v ∘ e)
    exact ⟨reindex e v D⟩
  · exact fun v => ⟨empty r v⟩
  · intro A _ ih v
    obtain ⟨D⟩ := ih (v ∘ some)
    exact ⟨adjoin v D (singleton r _)⟩

end Extension

def cover (r : ℕ) [NeZero r] [Finite I] (u : I → Rˣ) : Extension r u :=
  Classical.choice (Extension.exists_extension r u)

end AdjoiningRoots

end LeanK6.Divisibility.RootAlgebra
end
