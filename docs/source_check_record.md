# Source-check record (23 December 2026)

Every externally sourced fact used in the manuscript files, and where it was checked.

| item | use in package | source | check |
|---|---|---|---|
| Discrete Mathematics Guide for Authors: single anonymized review; abstract <= 250 words; title page with author details; numbered sections; elsarticle class; declarations | submission_checklist.md | https://www.sciencedirect.com/journal/discrete-mathematics/publish/guide-for-authors (page blocked to automated fetch; text from web-search index snippets of this URL) | accessed 2026-12-23; quotes recorded in submission_checklist.md |
| Elsevier Generative AI policy: required section title "Declaration of generative AI and AI-assisted technologies in the manuscript preparation process"; the template sentence "During the preparation of this work the author(s) used [NAME OF TOOL / SERVICE] in order to [REASON]. After using this tool/service, the author(s) reviewed and edited the content as needed and take(s) full responsibility for the content of the published article."; disclosure required for substantive use | declarations.md, manuscript §7 | https://www.elsevier.com/about/policies-and-standards/generative-ai-policies-for-journals | fetched 2026-12-23 (HTTP 200) |
| Erdős Problem #7 page: problem open; literature statements | Intro | https://www.erdosproblems.com/7 | fetched 2026-12-23, page last edited 22 Jan 2026 |
| Dai–Li–Li–Yi: 45|Q and min modulus <=9, arbitrary distinct moduli bound, squarefree 7 | Intro [8] | https://arxiv.org/abs/2611.15110 | fetched 2026-12-23 (submitted 11 Nov 2026) |
| Hough 2015 | Intro [5] | Annals of Math 181 (2015) 361–382, doi:10.4007/annals.2015.181.1.6 | Crossref |
| Hough–Nielsen 2019 | Intro [6] | Duke Math. J. 168 (2019) 3261–3295, doi:10.1215/00127094-2019-0058 | Crossref |
| BBMST 2022 | Intro [4] | Invent. math. 228 (2022) 377–414, doi:10.1007/s00222-021-01087-5 | Crossref |
| BBMST 2024 JEMS | Intro [7] | J. Eur. Math. Soc. 26 (2024) 75–109, doi:10.4171/jems/1357 | Crossref |
| Simpson 1985 | [3] and Theorem 3.1 attribution | Acta Arith. 45 (1985) 145–152, doi:10.4064/aa-45-2-145-152 | Crossref; IMPAN page |
| Simpson–Zeilberger 1991 | [17] | Acta Arith. 59 (1991) 59–70, doi:10.4064/aa-59-1-59-70 | Crossref |
| BFF 1986 | [11] | Acta Arith. 45 (1986) 375–379, doi:10.4064/aa-45-4-375-379 | Crossref |
| BFF 1987 | [12] | Acta Arith. 48 (1987) 73–79, doi:10.4064/aa-48-1-73-79 | Crossref |
| Guo–Sun 2005 | [13] | Adv. Appl. Math. 35 (2005) 182–187, doi:10.1016/j.aam.2005.01.004 | Crossref |
| Harrington–Sun–Wong 2022 | [14], cover letter | Discrete Math. 345 (2022) 112936, doi:10.1016/j.disc.2022.112936 | Crossref |
| Bispels et al. 2026 | [16], cover letter | Discrete Math. 349 (2026) 115013, doi:10.1016/j.disc.2026.115013 | Crossref |
| Balister survey 2024 | [15] | Surveys in Combinatorics 2024, 31–54, doi:10.1017/9781009490559.003 | Crossref |
| Lean 4 | [9] | CADE 28 (2021) 625–635 | book metadata |
| Mathlib 4.24.0 | [10] | github.com/leanprover-community/mathlib4 | local installation |

All numerical claims in the paper (21 candidates, 4671, 3882, 4320, 68/77, 829/385, etc.) were recomputed by exact Python Fraction arithmetic and are also decided in Lean (`decide +kernel`) in the cited files.
