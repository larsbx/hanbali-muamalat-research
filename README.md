# Hanbali commercial semantics

## First theorem: unchecked conditions cannot silently become clearance

`HanbaliMuamalat.lean` models a four-category initial screen with explicit checked-clear, identified-defect, and unknown inputs. A known defect blocks this screen, unknown inputs remain unresolved, and a finite profile requires certified coverage before returning a clearance *candidate*. It reuses the shared [Hanbali formal kernel](https://github.com/larsbx/hanbali-formal-kernel) and the [Islamic Deontic Algebra](https://github.com/larsbx/usul-al-fiqh-deontic-circuits)'s `Usul.Muamalat.Exchange` and `q12_mutual_consent_suffices` for an additional affirmative-consent layer.

The inherited consent theorem is about a narrow consent gate. Neither that theorem nor passing these four screening categories establishes contract validity. Riba, gharar, jahāla, and coercion are initial categories requiring further precise definitions and evidence; they do not exhaust all defects. Inputs are assumed reviewed; the code does not authenticate consent or identify defects from financial records.

## Source intake

- Review the inherited `Usul.Muamalat`, `Usul.Schema` and `Usul.Sadi` formal readings and their existing source/proposal records.
- Ibn Taymiyya and Ibn al-Qayyim commercial-law writings are intake targets; the pinned upstream corpus registry includes `ibn_taymiyya.qawaid_nuraniyya` / `openiti-nuraniyya-shamela21729`. Reuse the registered record where relevant: pin editions, exact passages, context, and review statuses before declaring doctrinal correspondence.
- Preserve the distinction between a candidate default for customs and specific transactional validity, enforceability, discharge, or settlement.

## Open proof obligations

1. Specify typed parties, authority, asset/obligation identities, subject matter, consent and contract lifecycle; reuse IDA target and judgment vocabulary.
2. Build source-reviewed negative constraints with explicit scope, applicability, evidence thresholds and exception handling.
3. Prove the behavior of a selected finite contract-state model under deposit, offer, acceptance, performance, rescission and discharge semantics; separate commercial facts from legal rulings.
4. Require complete policy coverage before reporting candidate clearance; prove that unknown, conflict and out-of-scope inputs cannot create authority.
5. Exercise withheld consent, missing facts, revoked authority, asset substitution, duplicate events, ambiguous terms, and conflicting or incomplete sources.

## Verification

Lean 4.34.1; `lake build` checks the starter module and closed fixtures, reporting axiom footprints. This is a formal research model, not legal, religious, financial or commercial authorization.
