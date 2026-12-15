# 10-Inch Leg Opening Jeans Tracker (Web App)

A local Python **Flask** web application and background scraper that continuously tracks resale marketplaces and streetwear brands for jeans matching:
- **Waist:** 29" to 31" (Size 30 ± 1" tolerance)
- **Leg Opening:** **Strictly 10.0" flat** (20.0" circumference / ~25.4 cm)
- **Inseam, Wash & Price:** Any

## Quick Start

1. Install dependencies:
   ```bash
   pip install -r requirements.txt
   ```
2. Run the web app (starts both the local website and the background scanner):
   ```bash
   python3 app.py
   ```
3. Open your browser to:
   **http://127.0.0.1:5050**

## Optional Features
- **Auto-Brand Discovery (Gemini API):** Set `GEMINI_API_KEY` in your environment (or in the Settings tab) so the tracker automatically invents new streetwear/Y2K/indie denim search queries on every cycle.
- **Discord Alerts:** Paste a Discord Webhook URL in the Settings tab (or set `DISCORD_WEBHOOK_URL`) to get instant pings whenever a new exact 10" leg opening pair drops.
- **Grailed Algolia Search:** Optionally set `GRAILED_ALGOLIA_APP_ID` and `GRAILED_ALGOLIA_API_KEY` for direct Grailed index polling alongside eBay and Poshmark.
